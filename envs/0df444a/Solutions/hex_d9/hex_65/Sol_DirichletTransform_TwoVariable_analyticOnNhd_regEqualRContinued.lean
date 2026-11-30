-- Prove2me | solution 1 for DirichletTransform.TwoVariable.analyticOnNhd_regEqualRContinued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:49:49.437205+00:00
-- url     : https://prove2.me/submissions/7560e206-422a-4db7-81ee-91ecabefd040

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Theorems.hex_a0.hex_33.Thm_DirichletTransform_TwoVariable_isRegEqualRContinuation_regEqualRContinued

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (regEqualRContinued t x y hz) univ :=
  (isRegEqualRContinuation_regEqualRContinued t x y hz).1
end DirichletTransform.TwoVariable
