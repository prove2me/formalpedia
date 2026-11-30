-- Prove2me | Theorems.hex_37.hex_a8.Thm_Auto_aux_gaussianBumpDecomposition_lambdaPlus_pos
-- name    : Auto.aux_gaussianBumpDecomposition_lambdaPlus_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:51:26.114892+00:00
-- url     : https://prove2.me/theorems/37a8124e-a668-53a2-8924-1acc8c32242d
-- title:
--   Auto: aux gaussian Bump Decomposition lambda Plus pos
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the scale assumptions imply positivity of
--   lambdaPlus.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14493-L14498
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14493-L14498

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

theorem Auto.aux_gaussianBumpDecomposition_lambdaPlus_pos {muMinus lambdaMinus lambdaPlus : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus) :
    0 < lambdaPlus := by sorry
