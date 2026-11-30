-- Prove2me | Theorems.hex_1d.hex_63.Thm_Auto_aux_compareBracketsReal_base
-- name    : Auto.aux_compareBracketsReal_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:47.123647+00:00
-- url     : https://prove2.me/theorems/1d632b9d-f431-4ef8-a051-7618398b862c
-- title:
--   Auto: aux compare Brackets Real base
-- statement:
--   For source label `Auto.compare_brackets` and public theorem
--    `compare_brackets`, this
--   reduces the real-exponent comparison to antitonicity of `Real.rpow` at a nonpositive exponent.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6245-L6262
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6245-L6262

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_compareBracketsReal_base (N : ℝ) {lam mu x y : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) (hmu : 0 < mu) (hlammu : lam ≤ mu)
    (hxy : lam * |y| ≤ mu * |x|) :
    Real.rpow mu (-N) * Real.rpow (1 + |x|) (-N) ≤
      Real.rpow lam (-N) * Real.rpow (1 + |y|) (-N) := by sorry
