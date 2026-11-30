-- Prove2me | Theorems.hex_41.hex_ef.Thm_Auto_aux_orthogonalDomination_square_add_square
-- name    : Auto.aux_orthogonalDomination_square_add_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:37.557372+00:00
-- url     : https://prove2.me/theorems/41efcaf5-d397-421a-b2c4-56f69d726b3b
-- title:
--   Auto: aux orthogonal Domination square add square
-- statement:
--   Source label `Auto.orthogonalDomination`; auxiliary for
--    `orthogonalDomination`, recording
--   the unit-vector Pythagorean identity for the parallel and transverse coefficients.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7166-L7175
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7166-L7175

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

theorem Auto.aux_orthogonalDomination_square_add_square
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (α₀ α₁ : E)
    (hα₀ : ‖α₀‖ = 1) (hα₁ : ‖α₁‖ = 1) :
    |inner ℝ α₀ (o.rightAngleRotation α₁)| ^ 2 + |inner ℝ α₀ α₁| ^ 2 = 1 := by sorry
