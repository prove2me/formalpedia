-- Prove2me | solution 1 for ThreeSum.TernaryNearCanonical.wordList_word
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:11:04.7482+00:00
-- url     : https://prove2.me/submissions/6865657c-6142-496b-97cf-070220b0f004

import Definitions.hex_c8.hex_c6.Def_Submission_ThreeSum_TernaryNearBankEnumeration
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Definitions.hex_59.hex_ae.Def_Submission_ThreeSum_LightTernaryNearPair
import Definitions.hex_d1.hex_40.Def_Submission_ThreeSum_TernaryNearCanonical
import Theorems.hex_3f.hex_ab.Thm_ThreeSum_TernaryBankEnumeration_wordList_fromList


set_option autoImplicit false
open ThreeSum ThreeSum.TernaryNearCanonical
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryBankEnumeration
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 2000000
namespace ThreeSum.TernaryNearCanonical
theorem _root_.solution {N D j : ℕ} (Q : TritWord N)
    (hj : j<(TernaryNearEnumeration.words (wordList Q) D).length) :
    wordList (word Q D j)=(TernaryNearEnumeration.words (wordList Q) D)[j] := by
  unfold word
  rw [dif_pos hj]
  exact wordList_fromList _ _ _
end ThreeSum.TernaryNearCanonical
