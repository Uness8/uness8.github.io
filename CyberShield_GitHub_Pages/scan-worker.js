import { scanUrls } from './assets/scanner.js';

self.onmessage = async event => {
  const {id,urls} = event.data || {};
  try {
    const results = await scanUrls(urls, progress => self.postMessage({id,progress}));
    self.postMessage({id,results});
  } catch (error) {
    self.postMessage({id,error:String(error?.message || error)});
  }
};
