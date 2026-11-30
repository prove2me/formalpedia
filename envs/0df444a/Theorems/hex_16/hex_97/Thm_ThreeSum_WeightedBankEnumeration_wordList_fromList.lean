-- Prove2me | Theorems.hex_16.hex_97.Thm_ThreeSum_WeightedBankEnumeration_wordList_fromList
-- name    : ThreeSum.WeightedBankEnumeration.wordList_fromList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T06:35:40.173211+00:00
-- url     : https://prove2.me/theorems/1697ab40-a275-4827-b98e-e0f71a9ffbf9
-- title:
--   Weighted Bank Enumeration: word List from List
-- statement:
--   The Weighted Bank Enumeration construction uses the word List from List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/BankEnumeration.lean#L58-L63
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/BankEnumeration.lean#L58-L63

import Definitions.hex_fd.hex_96.Def_Submission_Weighted_Addresses
import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_06.hex_dc.Def_Submission_Weighted_BankEnumeration
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedBankEnumeration
open ThreeSum.WeightedEnumeration ThreeSum.WeightedAddresses
open ThreeSum.TernaryJointType

theorem ThreeSum.WeightedBankEnumeration.wordList_fromList {N : ℕ} (xs : List ℕ) (hlen : xs.length = N)
    (hdigits : ∀ d ∈ xs, d < 3) : wordList (fromList xs hlen hdigits) = xs := by sorry
