-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.constant_of_transform_nonempty_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:37.006891+00:00
-- url     : https://prove2.me/submissions/a914d24d-c458-4b91-88b8-c70bb3db8bb6

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_Walsh4_inversion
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
    (h0 : transform m ∅ = total)
    (h : ∀ I : Index, I.Nonempty → transform m I = 0) :
    ∀ s : Pattern, m s = total / 16 := by
  intro s
  rw [inversion m s]
  have hsum :
      (∑ I : Index, char I s * transform m I) = total := by
    classical
    calc
      (∑ I : Index, char I s * transform m I)
          = char ∅ s * transform m ∅ := by
              apply Finset.sum_eq_single
              · intro I _ hIne
                have hInonempty : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIne
                simp [h I hInonempty]
              · simp
      _ = total := by simp [h0]
  rw [hsum]
  ring
end SoberonConvexBody.Walsh4
