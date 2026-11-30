-- Prove2me | solution 1 for GlobalTheory.SphCyclic.continuous_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:31.247872+00:00
-- url     : https://prove2.me/submissions/28757ab2-98f1-4106-a791-59d4510b5006

import Mathlib
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIntegralGLMulRightComplexProductSigma
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_f5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfFixedLine
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.SphCyclic
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.SphCyclic
theorem _root_.solution {f : G → ℂ} (hf : ∀ᶠ g in 𝓝 (1 : G), ∀ x, f (x * g) = f x) : Continuous f := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_).continuous
  have h1 : Filter.Tendsto (fun b : G => a⁻¹ * b) (𝓝 a) (𝓝 1) := by
    have := (continuous_const_mul a⁻¹).tendsto a
    rwa [inv_mul_cancel] at this
  filter_upwards [h1.eventually hf] with b hb
  rw [← hb a, mul_inv_cancel_left]
end GlobalTheory.SphCyclic
