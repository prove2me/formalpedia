-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.D_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:21:39.460428+00:00
-- url     : https://prove2.me/submissions/d269f687-a0a5-4334-9f57-e5b50efcce04

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_cc.hex_e2.Thm_PI_ComplexConjugateDerivative_D_eq
import Theorems.hex_0c.hex_b7.Thm_PI_ComplexConjugateDerivative_hasDerivAt_D_of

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
theorem _root_.solution {b : Bool} {X g : B.Mat k r} {f₁ f₂ : B.Mat k r → E} (h₁ : SS k r f₁) (h₂ : SS k r f₂)
    (hg : g ∈ B.GV k r) (hX : B.inLie k r X) :
    D b X (f₁ + f₂) g = D b X f₁ g + D b X f₂ g := by
  rw [D_eq]
  exact ((hasDerivAt_D_of h₁ hg hX).add (hasDerivAt_D_of h₂ hg hX)).deriv
end PI.ComplexConjugateDerivative
