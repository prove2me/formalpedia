-- Prove2me | solution 1 for Auto.aux_reduction_W_one_kernel_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:37.269715+00:00
-- url     : https://prove2.me/submissions/d4420490-1a1f-4060-a78c-e7d74a6757de

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_0f.hex_b8.Thm_Auto_aux_reduction_W_one_coordinates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w₁ p : ℝ) :
    W 1 (-w₁ - p, w₁ - p) =
      (-Real.sqrt 2 * p, Real.sqrt 2 * w₁) := by
  calc
    W 1 (-w₁ - p, w₁ - p) = W 1 ((-p) - w₁, (-p) + w₁) := by
      congr 2 <;> ring
    _ = (Real.sqrt 2 * (-p), Real.sqrt 2 * w₁) :=
      aux_reduction_W_one_coordinates (-p) w₁
    _ = (-Real.sqrt 2 * p, Real.sqrt 2 * w₁) := by ring_nf
end Auto
