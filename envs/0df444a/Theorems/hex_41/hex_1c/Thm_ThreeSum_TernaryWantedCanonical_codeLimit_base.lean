-- Prove2me | Theorems.hex_41.hex_1c.Thm_ThreeSum_TernaryWantedCanonical_codeLimit_base
-- name    : ThreeSum.TernaryWantedCanonical.codeLimit_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:25:23.01186+00:00
-- url     : https://prove2.me/theorems/411ca6c7-94d4-4a09-a45d-8be1ffba3957
-- title:
--   Ternary Wanted Canonical: code Limit base
-- statement:
--   The Ternary Wanted Canonical construction uses the code Limit base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryWantedCanonical.lean#L29-L32
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryWantedCanonical.lean#L29-L32

import Definitions.hex_37.hex_78.Def_Submission_ThreeSum_TernaryWantedRadix
import Definitions.hex_2a.hex_be.Def_Submission_ThreeSum_TernaryWantedCanonical
import Theorems.hex_20.hex_34.Thm_ThreeSum_TernaryWantedRadix_codeLimit_base

set_option autoImplicit false
open ThreeSum ThreeSum.TernaryWantedCanonical
open TernaryWantedRadix

theorem ThreeSum.TernaryWantedCanonical.codeLimit_base {N code R j : ℕ} (hN : 1 ≤ N) :
    code+R ≤ codeLimit N code R j := by sorry
