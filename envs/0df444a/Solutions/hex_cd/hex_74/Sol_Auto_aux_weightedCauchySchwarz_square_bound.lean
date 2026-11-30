-- Prove2me | solution 1 for Auto.aux_weightedCauchySchwarz_square_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:10:31.043029+00:00
-- url     : https://prove2.me/submissions/6e0d3e32-4f61-430a-845c-0d0ca55ab690

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {T X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : |T| ≤ Real.sqrt X * Real.sqrt Y) :
    |T| ^ 2 ≤ X * Y := by
  calc
    |T| ^ 2 ≤ (Real.sqrt X * Real.sqrt Y) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg T)
        (mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y))).mpr h
    _ = X * Y := by rw [mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]
end Auto
