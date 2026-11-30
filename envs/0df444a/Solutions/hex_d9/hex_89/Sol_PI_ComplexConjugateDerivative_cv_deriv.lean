-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.cv_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:32:10.545386+00:00
-- url     : https://prove2.me/submissions/f133d27b-e3fb-4f21-88fd-70ba6044f137

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_0a.hex_90.Thm_PI_ComplexConjugateDerivative_exp_deriv
import Theorems.hex_6d.hex_55.Thm_PI_ComplexConjugateDerivative_mulL_apply
import Theorems.hex_e2.hex_9b.Thm_PI_ComplexConjugateDerivative_mulR_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution (b : Bool) (X g : B.Mat k r) : HasDerivAt (cv b X g) (vel b X g) 0 := by
  cases b with
  | true =>
    show HasDerivAt (fun t : ℝ => NormedSpace.exp (-((t : ℂ) • X)) * g) (-(X * g)) 0
    have h := (mulR g).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (exp_deriv (-X))
    have e1 : (⇑(mulR g) ∘ fun t : ℝ => NormedSpace.exp ((t : ℂ) • -X)) =
        fun t : ℝ => NormedSpace.exp (-((t : ℂ) • X)) * g := by
      funext t
      simp only [Function.comp, mulR_apply, smul_neg]
    have e2 : (mulR g) (-X) = -(X * g) := by
      rw [mulR_apply]
      exact neg_mul X g
    rw [e1] at h
    exact h.congr_deriv e2
  | false =>
    show HasDerivAt (fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X)) (g * X) 0
    have h := (mulL g).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (exp_deriv X)
    have e1 : (⇑(mulL g) ∘ fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) =
        fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X) := by
      funext t
      rfl
    rw [e1] at h
    exact h.congr_deriv (mulL_apply g X)
end PI.ComplexConjugateDerivative
