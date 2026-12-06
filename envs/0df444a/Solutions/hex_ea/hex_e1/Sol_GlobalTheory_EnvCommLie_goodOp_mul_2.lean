-- Prove2me | solution 2 for GlobalTheory.EnvCommLie.goodOp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:05.547464+00:00
-- url     : https://prove2.me/submissions/d073e5e9-2870-4b6a-9085-ce66fab726d5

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
namespace GlobalTheory.EnvCommLie
theorem _root_.solution {A B : Module.End ℂ (smSub (expMap j s))} (hA : GoodOp σ j s A) (hB : GoodOp σ j s B) :
    GoodOp σ j s (A * B) := by
  intro Ψ Ψ' h1 h2 h3
  obtain ⟨b1, b2, b3⟩ := hB Ψ Ψ' h1 h2 h3
  exact hA (fun t => B (Ψ t)) (fun t => B (Ψ' t)) b1 b2 b3
end GlobalTheory.EnvCommLie
