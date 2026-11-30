-- Prove2me | Theorems.hex_1f.hex_5f.Thm_NonLengthBoundedRecoding_nonLengthBoundedRecoding_not_decidable
-- name    : NonLengthBoundedRecoding.nonLengthBoundedRecoding_not_decidable
-- status  : Open
-- author  : @hao jia
-- created : 2026-11-30T14:41:50.555878+00:00
-- url     : https://prove2.me/theorems/1f5f435c-a761-5130-b954-c117e5f74735
-- title:
--   An unbounded-preimage recoding can have an undecidable positive image
-- statement:
--   For the concrete Boolean-string language of codes of finite deterministic one-tape machines paired with a unary bound, where the machine halts on blank input within that many transitions, there is a total polynomial-time recoding to Boolean strings whose images of the language and its complement are disjoint, while the positive image is undecidable. This is the unbounded-preimage-length counterexample; it asserts neither a bounded-preimage reduction result nor a CJW hardness witness.
-- source:
--   P01:v2:20261129T014600Z:01; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-29/P02v220261129T013645Z01-P01v220261129T014600Z01.jsonl, event evidence_report.

import Definitions.hex_75.hex_5a.Def_Def_NonLengthBoundedRecoding

theorem NonLengthBoundedRecoding.nonLengthBoundedRecoding_not_decidable : NonLengthBoundedRecoding.FullClaim := by sorry
