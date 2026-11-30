-- Prove2me | Theorems.hex_0b.hex_04.Thm_Auto_aux_reduction_diagonal_convolution_l1_bound
-- name    : Auto.aux_reduction_diagonal_convolution_l1_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:44.380133+00:00
-- url     : https://prove2.me/theorems/0b048417-4eb4-5126-983d-9ea938ba4fff
-- title:
--   Auto: aux reduction diagonal convolution l1 bound
-- statement:
--   The Fubini `L¹` bound for the diagonal convolution that defines `reductionNKernel`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5925-L5986
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5925-L5986

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_diagonal_convolution_l1_bound
    (M : RealPlane → ℝ) (hM : MemW0 M) (rho : ℝ → ℝ) (hrho : MemW0 rho) :
    eLpNorm (fun v : RealPlane =>
      ∫ p : ℝ, M (v.1 - p, v.2 - p) * rho p) 1 volume ≤
      ENNReal.ofReal ((∫ v : RealPlane, ‖M v‖) * ∫ p : ℝ, ‖rho p‖) := by sorry
