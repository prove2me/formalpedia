-- Prove2me | solution 1 for SYK.GaussianChaos.coordDeriv_aeval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:40.515695+00:00
-- url     : https://prove2.me/submissions/dd128031-71d5-4ea5-980d-66f5d049c451

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι]
namespace SYK.GaussianChaos
theorem _root_.solution (i : ι) (p : Polynomial ℤ) (g : ι → ℝ) :
    coordDeriv i (fun h => Polynomial.aeval (h i) p) g =
      Polynomial.aeval (g i) (Polynomial.derivative p) := by
  classical
  simp [coordDeriv, Polynomial.deriv_aeval]
end SYK.GaussianChaos
