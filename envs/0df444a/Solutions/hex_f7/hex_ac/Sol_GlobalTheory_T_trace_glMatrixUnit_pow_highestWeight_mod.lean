-- Prove2me | solution 1 for GlobalTheory.T.trace_glMatrixUnit_pow_highestWeight_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:52:43.34263+00:00
-- url     : https://prove2.me/submissions/e2c507da-f0ff-4e04-afd7-7ae2fa8b3d29

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceGlMatrixUnitPowHighestWeightMod
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_5f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceGlMatrixUnitPowHighestWeightModStatement
import Theorems.hex_0a.hex_f2.Thm_GlobalTheory_Alc_trace_pow_hw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (N : ℕ) (E : Matrix (Fin N) (Fin N) (Module.End R V)), GlRel E → ∀ (M : Submodule R V), (∀ a b, ∀ f ∈ M, E a b f ∈ M) → ∀ (μ : Fin N → R) (v : V), (∀ a b, a < b → E a b v ∈ M) → (∀ a, E a a v - μ a • v ∈ M) → ∀ k : ℕ, (E ^ k).trace v - hcVal R μ k • v ∈ M := by
  first | exact @GlobalTheory.Alc.trace_pow_hw | exact GlobalTheory.Alc.trace_pow_hw | (intros; apply GlobalTheory.Alc.trace_pow_hw <;> assumption)
end _root_.GlobalTheory.T
