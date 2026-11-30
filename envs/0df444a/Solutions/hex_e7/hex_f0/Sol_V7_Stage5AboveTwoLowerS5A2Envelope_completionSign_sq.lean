-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completionSign_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:08:57.699439+00:00
-- url     : https://prove2.me/submissions/26ef7029-80cf-46c2-b8cc-035e30a6e9e7

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T)
    (hxi₁ : ∀ i < T, data₁.xi i = 1 ∨ data₁.xi i = -1)
    (hxi₂ : ∀ i < T, data₂.xi i = 1 ∨ data₂.xi i = -1)
    (k : Fin d) : (completionSign data₁ data₂ k) ^ (2 : ℕ) = 1 := by
  classical
  unfold completionSign
  split_ifs with h
  · let i := Classical.choose h
    have hi : i.val < T := i.isLt
    rcases hxi₁ i.val hi with h1 | h1 <;>
      rcases hxi₂ i.val hi with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · norm_num
end V7.Stage5AboveTwoLowerS5A2Envelope
