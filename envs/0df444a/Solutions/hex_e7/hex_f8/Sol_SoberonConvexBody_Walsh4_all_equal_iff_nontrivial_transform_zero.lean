-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.all_equal_iff_nontrivial_transform_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:01.010337+00:00
-- url     : https://prove2.me/submissions/e7e53149-e6f3-48bd-919c-4811aaf5a3f9

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_db.hex_97.Thm_SoberonConvexBody_Walsh4_transform_eq_zero_of_constant
import Theorems.hex_df.hex_a2.Thm_SoberonConvexBody_Walsh4_constant_of_transform_nonempty_zero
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
    (m : Pattern → ℝ) (total : ℝ)
    (htotal : (∑ s : Pattern, m s) = total) :
    (∀ s : Pattern, m s = total / 16) ↔
      (∀ I : Index, I.Nonempty → transform m I = 0) := by
  constructor
  · intro hm
    exact transform_eq_zero_of_constant m (total / 16) hm
  · intro hzero s
    apply constant_of_transform_nonempty_zero m total
    · simpa [transform_empty] using htotal
    · exact hzero
end SoberonConvexBody.Walsh4
