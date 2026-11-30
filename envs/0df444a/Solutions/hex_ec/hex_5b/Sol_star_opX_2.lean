-- Prove2me | solution 2 for star_opX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:48:11.70615+00:00
-- url     : https://prove2.me/submissions/9a8919f7-3917-4ac3-90e6-dd23a4d30698

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ef.hex_14.Thm_star_shift
public import Theorems.hex_6a.hex_67.Thm_star_shiftAdj

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal
theorem _root_.solution (k : ℝ) : star (opX k) = -opX k := by
  rw [opX, star_smul]
  have hsum : star (shift + shiftAdj) = shift + shiftAdj := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_add,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_shift, star_shiftAdj]
    abel
  rw [hsum]
  rw [show -((-(Complex.I * k / 2)) • (shift + shiftAdj)) =
      (-(-(Complex.I * k / 2))) • (shift + shiftAdj) from (neg_smul _ _).symm]
  congr 1
  · simp [Complex.star_def, Complex.conj_ofReal]
    ring
