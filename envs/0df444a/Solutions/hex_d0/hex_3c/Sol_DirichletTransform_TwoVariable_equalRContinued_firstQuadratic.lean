-- Prove2me | solution 1 for DirichletTransform.TwoVariable.equalRContinued_firstQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:03:56.260339+00:00
-- url     : https://prove2.me/submissions/4932bbe6-a977-4e7d-9ff8-57c381a8b40f

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Theorems.hex_37.hex_f6.Thm_DirichletTransform_TwoVariable_regEqualRContinued_firstQuadratic

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ) (hz : FirstQuadraticDomain x y)
    (_hβ : IsCarlsonGammaRegular (β + 1 / 2)) :
    equalRContinued (2 * t) x y hz.1 β = Gamma (β + 1 / 2) * regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (β + t) (1 / 2 - t)) := by
  rw [equalRContinued, regEqualRContinued_firstQuadratic t β x y hz]
end DirichletTransform.TwoVariable
