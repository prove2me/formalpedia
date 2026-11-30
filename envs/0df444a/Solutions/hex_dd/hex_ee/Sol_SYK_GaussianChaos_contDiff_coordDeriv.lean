-- Prove2me | solution 1 for SYK.GaussianChaos.contDiff_coordDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:59:27.370276+00:00
-- url     : https://prove2.me/submissions/27dc3c9b-b8b5-4d19-a3ad-563ca32d1200

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (i : ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (coordDeriv i f) := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hconst : ContDiff ℝ ⊤
      (fun _ : ι → ℝ => (Pi.single i (1 : ℝ) : ι → ℝ)) := by
    fun_prop
  have h := hfd.clm_apply hconst
  simpa only [← coordDeriv_eq_fderiv i (hf.of_le (by norm_num))] using h
end SYK.GaussianChaos
