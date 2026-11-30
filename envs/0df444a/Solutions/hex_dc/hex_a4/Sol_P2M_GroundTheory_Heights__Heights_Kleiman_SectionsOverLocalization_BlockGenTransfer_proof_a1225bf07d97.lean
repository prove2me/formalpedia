-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BlockGenTransfer_proof_a1225bf07d97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:42:38.187152+00:00
-- url     : https://prove2.me/submissions/b8b137c2-bde7-4680-a6fc-f1636cc3a898

import Mathlib
import Definitions.hex_1e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_cb.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartRingBlockVecIff
import Theorems.hex_c5.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ne_zero_of_mIdealOver_le_27410f699c1c
import Theorems.hex_c8.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartRing_blockVec_iff_f2b5d7a407b5
import Theorems.hex_28.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_rename_blockRatio_ce1249f6f2f0
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace BlockGenTransfer
theorem _root_.solution (hk : ChartKernel.Statement) : BlockGenTransfer.Statement := by
  intro S _ K _ _ ι _ Ω _ _ y k₀ hB Ω' _ _ y' hne hle j hj k
  have hy := ne_zero_of_mIdealOver_le hle
  obtain ⟨c, hck₀, hc⟩ : ∃ c : ∀ k, ι k, c k₀ = j ∧ ∀ k, y' ⟨k, c k⟩ ≠ 0 := by
    choose c₀ hc₀ using hne
    refine ⟨Function.update c₀ k₀ j, Function.update_self _ _ _, fun k' => ?_⟩
    by_cases h : k' = k₀
    · cases h
      rw [Function.update_self]
      exact hj
    · rw [Function.update_of_ne h]
      exact hc₀ k'
  have hb₀ : y ⟨k, c k⟩ ≠ 0 := hy _ (hc k)
  obtain ⟨w, hw, hsum⟩ := hB j (hy _ hj) k
  choose P hP using fun a b => (mem_chartRing_blockVec_iff y k₀ j _).1 (hw a b)
  let φ : (Σ _ : Unit, ι k₀) → (Σ k, ι k) := fun v => ⟨k₀, v.2⟩
  have hR1 : ∀ a b, aeval (fun p => y p / y ⟨p.1, c p.1⟩)
      (X ⟨k, a⟩ * rename φ (P (c k) b) - rename φ (P a b)) = 0 := by
    intro a b
    simp only [map_sub, map_mul, aeval_X, φ, aeval_rename_blockRatio, hck₀, hP]
    field_simp
    ring
  have hR2 : aeval (fun p => y p / y ⟨p.1, c p.1⟩)
      (∑ b, X ⟨k, b⟩ * rename φ (P (c k) b) - 1) = 0 := by
    simp only [map_sub, map_sum, map_mul, map_one, aeval_X, φ, aeval_rename_blockRatio, hck₀, hP]
    rw [sub_eq_zero, ← hsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  refine ⟨fun b => aeval (fun v : (Σ _ : Unit, ι k₀) => y' ⟨k₀, v.2⟩ / y' ⟨k₀, j⟩) (P (c k) b) / y' ⟨k, c k⟩,
    fun a b => ?_, ?_⟩
  · have h1 := hk S K ι Ω y Ω' y' hle c hc _ (hR1 a b)
    simp only [map_sub, map_mul, aeval_X, φ, aeval_rename_blockRatio, hck₀, sub_eq_zero] at h1
    rw [mem_chartRing_blockVec_iff]
    refine ⟨P a b, ?_⟩
    rw [← h1]
    ring
  · have h2 := hk S K ι Ω y Ω' y' hle c hc _ hR2
    simp only [map_sub, map_sum, map_mul, map_one, aeval_X, φ, aeval_rename_blockRatio, hck₀,
      sub_eq_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
end BlockGenTransfer
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
