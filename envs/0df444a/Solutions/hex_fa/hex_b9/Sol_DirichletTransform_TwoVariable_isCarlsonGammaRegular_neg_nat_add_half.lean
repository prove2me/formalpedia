-- Prove2me | solution 1 for DirichletTransform.TwoVariable.isCarlsonGammaRegular_neg_nat_add_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:54:41.53215+00:00
-- url     : https://prove2.me/submissions/b4a077d3-ff9f-4b9e-a858-e1b10f7aa970

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (n : ℕ) :
    IsCarlsonGammaRegular (-(n : ℂ) + 1 / 2) := by
  intro m hm
  have H : (2 : ℂ) * m + 1 = 2 * n := by linear_combination 2 * hm
  have Hnat : 2 * m + 1 = 2 * n := by exact_mod_cast H
  omega
end DirichletTransform.TwoVariable
