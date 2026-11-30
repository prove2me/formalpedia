-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.D_eq_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:03:12.780728+00:00
-- url     : https://prove2.me/submissions/876a6499-6dc4-44a8-ad32-fb79fbf60d45

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_cc.hex_e2.Thm_PI_ComplexConjugateDerivative_D_eq
import Theorems.hex_96.hex_3d.Thm_PI_ComplexConjugateDerivative_hasDerivAt_D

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
theorem _root_.solution {b : Bool} {X g : B.Mat k r} {f f' : B.Mat k r → E} {U : Set (B.Mat k r)}
    (hU : IsOpen U) (hgU : g ∈ U) (hgG : g ∈ B.GV k r) (hfe : ∀ h ∈ U, h ∈ B.GV k r → f h = f' h)
    (hd : DifferentiableAt ℝ f' g) (hX : B.inLie k r X) :
    D b X f g = fderiv ℝ f' g (vel b X g) := by
  rw [D_eq]
  exact (hasDerivAt_D hU hgU hgG hfe hd hX).deriv
end PI.ComplexConjugateDerivative
