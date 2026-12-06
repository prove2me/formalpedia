-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.hasDerivAt_transl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:27:09.44468+00:00
-- url     : https://prove2.me/submissions/e6daaffb-d833-455b-a18d-e5bf59be283c

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Theorems.hex_05.hex_76.Thm_GlobalTheory_EnvCommLie_expMap_add_smul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (H : IsLieData σ j s) {φ : G → ℂ} (hφ : Sm (expMap j s) φ) (X : L) (t : ℝ) (x : G) :
    HasDerivAt (fun t => φ (x * expMap j s (t • X))) (Der (expMap j s) X φ (x * expMap j s (t • X))) t := by
  have h1 : HasDerivAt (fun h : ℝ => φ (x * expMap j s (t • X) * expMap j s (h • X)))
      (Der (expMap j s) X φ (x * expMap j s (t • X))) (t - t) := by
    rw [sub_self]
    exact (Sm.differentiableAt hφ _ X).hasDerivAt
  have h2 := h1.comp_sub_const t t
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  change φ (x * expMap j s (u • X)) = φ (x * expMap j s (t • X) * expMap j s ((u - t) • X))
  rw [mul_assoc, ← expMap_add_smul H, add_sub_cancel]
