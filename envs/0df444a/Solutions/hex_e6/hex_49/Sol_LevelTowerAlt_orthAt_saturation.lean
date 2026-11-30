-- Prove2me | solution 1 for LevelTowerAlt.orthAt_saturation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:52.030137+00:00
-- url     : https://prove2.me/submissions/bf10a500-293b-4d59-9a00-728cd8bb4882

import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights TensorProduct
namespace LevelTowerAlt
theorem _root_.solution {L : Type} [Field L] [NumberField L] (B : HermitianBundle.{0} L)
    {F F' G G' : Submodule (𝓞 L) B.carrier} (h : OrthAt B F F') (hG : ∀ x ∈ G, ∃ a : 𝓞 L, a ≠ 0 ∧ a • x ∈ F)
    (hG' : ∀ x ∈ G', ∃ a : 𝓞 L, a ≠ 0 ∧ a • x ∈ F') : OrthAt B G G' := by
  intro σ x hx y hy
  obtain ⟨a, ha, hx⟩ := hG x hx
  obtain ⟨b, hb, hy⟩ := hG' y hy
  have h1 : inner ℂ (fibreVec B.metric σ (a • x)) (fibreVec B.metric σ (b • y)) = 0 := h σ _ hx _ hy
  rw [fibreVec_smul, fibreVec_smul, inner_smul_left, inner_smul_right] at h1
  have ha' : σ (a : L) ≠ 0 := by
    rw [map_ne_zero]
    exact_mod_cast ha
  have hb' : σ (b : L) ≠ 0 := by
    rw [map_ne_zero]
    exact_mod_cast hb
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ((map_ne_zero _).2 ha'))).resolve_left hb'
end LevelTowerAlt
