-- Prove2me | solution 1 for SeveralComplexVariables.partialDeriv_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:37.527152+00:00
-- url     : https://prove2.me/submissions/c084afe9-8826-45a2-ad9b-253f44b01c43

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace SeveralComplexVariables
theorem _root_.solution {f g : (ι → ℂ) → F} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (i : ι) :
    partialDeriv i (f - g) z = partialDeriv i f z - partialDeriv i g z := by
  exact deriv_sub (hasDerivAt_update_of_differentiableAt hf i).differentiableAt
    (hasDerivAt_update_of_differentiableAt hg i).differentiableAt
end SeveralComplexVariables
