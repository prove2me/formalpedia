-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.transform_eq_zero_of_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:38.992736+00:00
-- url     : https://prove2.me/submissions/308166d1-1722-49d2-a041-4b88048fa329

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_db.hex_ac.Thm_SoberonConvexBody_Walsh4_charZ_sum_nonempty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution
    (m : Pattern → ℝ) (a : ℝ) (hm : ∀ s, m s = a) :
    ∀ I : Index, I.Nonempty → transform m I = 0 := by
  intro I hI
  unfold transform
  simp_rw [hm]
  rw [← Finset.sum_mul]
  have hz : (∑ s : Pattern, char I s) = 0 := by
    unfold char
    exact_mod_cast charZ_sum_nonempty I hI
  rw [hz]
  simp
end SoberonConvexBody.Walsh4
