-- Prove2me | Theorems.hex_45.hex_85.Thm_Auto_aux_faaDiBruno_scaledGaussian_iteratedDeriv
-- name    : Auto.aux_faaDiBruno_scaledGaussian_iteratedDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:59:43.670736+00:00
-- url     : https://prove2.me/theorems/4585c6d7-845d-56d7-9e9f-a13b2053f1e4
-- title:
--   Auto: aux faa Di Bruno scaled Gaussian iterated Deriv
-- statement:
--   The Auto construction uses the aux faa Di Bruno scaled Gaussian iterated Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11514-L11521
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11514-L11521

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

theorem Auto.aux_faaDiBruno_scaledGaussian_iteratedDeriv (k : ℕ) (t xi : ℝ) :
    iteratedDeriv k (fun y : ℝ => Auto.gaussian (t * y)) xi =
      t ^ k * iteratedDeriv k Auto.gaussian (t * xi) := by sorry
