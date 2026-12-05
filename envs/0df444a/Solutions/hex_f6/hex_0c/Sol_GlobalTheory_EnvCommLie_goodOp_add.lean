-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.goodOp_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:44:14.011019+00:00
-- url     : https://prove2.me/submissions/b2fd2097-24ca-4aec-867f-ac41f477177b

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
open GlobalTheory GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}
theorem solution {A B : Module.End ℂ (smSub (expMap j s))} (hA : GoodOp σ j s A) (hB : GoodOp σ j s B) :
    GoodOp σ j s (A + B) := by
  intro Ψ Ψ' h1 h2 h3
  obtain ⟨a1, a2, a3⟩ := hA Ψ Ψ' h1 h2 h3
  obtain ⟨b1, b2, b3⟩ := hB Ψ Ψ' h1 h2 h3
  simp only [LinearMap.add_apply, Submodule.coe_add]
  exact ⟨fun g P _ _ c hc hu => (a1 g P c hc hu).add (b1 g P c hc hu),
    fun g P _ _ c hc hu => (a2 g P c hc hu).add (b2 g P c hc hu), fun t x => (a3 t x).add (b3 t x)⟩
