-- Prove2me | solution 1 for GroundTheory.Global.map_smul_adeleMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:16:08.421876+00:00
-- url     : https://prove2.me/submissions/c07cb67b-237d-42d2-a96a-2e44cf5d9736

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Theorems.hex_b8.hex_92.Thm_GroundTheory_Global_coe_finprod_nnnorm
import Theorems.hex_48.hex_d8.Thm_GroundTheory_Global_map_prodMap_mul_left_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace IsDedekindDomain
  MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (a : IdeleGroup K) :
    (adeleMeasure K).map (fun x ↦ a • x) =
      ENNReal.ofReal ((IdeleGroup.ideleModule K a : ℝ))⁻¹ • adeleMeasure K := by
  have hsplit : (fun x : 𝔸[K] ↦ a • x) = Prod.map
      (fun y ↦ ((IdeleGroup.toInfinite K a : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) * y)
      (fun y ↦ ((IdeleGroup.toFinite K a : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) * y) :=
    funext fun _ ↦ rfl
  have hc : ENNReal.ofReal ‖(((IdeleGroup.toInfinite K a)⁻¹ : (InfiniteAdeleRing K)ˣ) :
      InfiniteAdeleRing K)‖ * ((∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ‖(((IdeleGroup.toFinite K a)⁻¹ : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) v‖₊ : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((IdeleGroup.ideleModule K a : ℝ))⁻¹ := by
    have hnn : (0 : ℝ) ≤ ‖((IdeleGroup.toInfinite K a⁻¹ : (InfiniteAdeleRing K)ˣ) :
        InfiniteAdeleRing K)‖ := by
      rw [InfiniteAdeleRing.norm_def]
      exact Finset.prod_nonneg fun w _ ↦ pow_nonneg (norm_nonneg _) _
    rw [← map_inv, ← map_inv, ← ENNReal.ofReal_coe_nnreal, coe_finprod_nnnorm,
      ← ENNReal.ofReal_mul hnn, ← Positive.coe_inv, ← map_inv,
      IdeleGroup.ideleModule_apply]
    rfl
  rw [hsplit, ← hc]
  exact map_prodMap_mul_left_prod _ _
end GroundTheory.Global
