-- Prove2me | Theorems.hex_2c.hex_f7.Thm_Auto_aux_reductionGaussianTerm_nonneg
-- name    : Auto.aux_reductionGaussianTerm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:25.9784+00:00
-- url     : https://prove2.me/theorems/2cf7c39c-c763-5a42-b011-bd8a603799a0
-- title:
--   Auto: aux reduction Gaussian Term nonneg
-- statement:
--   Pointwise nonnegativity of each enumerated Gaussian-majorant term.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6196-L6206
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6196-L6206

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

theorem Auto.aux_reductionGaussianTerm_nonneg {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (N : ℕ) (j : ℤ) (x : RealVector 1 × RealVector 1) :
    0 ≤ aux_reductionGaussianTerm D h w N j x := by sorry
