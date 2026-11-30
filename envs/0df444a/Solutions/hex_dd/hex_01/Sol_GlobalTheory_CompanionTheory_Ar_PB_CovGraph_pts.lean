-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovGraph.pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:23.343129+00:00
-- url     : https://prove2.me/submissions/04aec729-d668-454e-8ab9-91b5f8814433

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_56.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEqStatement
import Definitions.hex_d9.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBlockFieldEqStatement
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ScaledCoordinatesValueAtPointStatement
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
import Definitions.hex_49.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPointStatement
import Definitions.hex_c2.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBaseBlockValueStatement
import Definitions.hex_0c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPointsStatement
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Theorems.hex_ea.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_mCoordIdeal_torus
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_T_coordinate_ratio_value_at_point
import Theorems.hex_11.hex_fb.Thm_GlobalTheory_T_flag_cover_base_block_value
import Theorems.hex_0b.hex_db.Thm_GlobalTheory_T_flag_cover_base_point_maps_to_points
import Theorems.hex_04.hex_5f.Thm_GlobalTheory_T_flag_cover_frames_lift_point
import Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points
import Theorems.hex_35.hex_bb.Thm_GlobalTheory_T_scaled_coordinates_value_at_point
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M), ∀ z ∈ mcPts (mCoordIdeal y'), ∀ w ∈ mcPts (mCoordIdeal y), CovMap.IsImg Cv z w →
    pairV w z ∈ mcPts (mCoordIdeal (pairV (transPt Cv) y')) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M K' _ ι' _ Φ' _ y' M' Cv z hz w hw himg
  obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.flag_model_base_projection_points K' ι' Φ' y' Ψ N j M'
  obtain ⟨-, g2, -⟩ := GlobalTheory.T.flag_model_base_projection_points K ι Φ y Ψ N j M
  obtain ⟨F', hF', hG'⟩ := h2 _ (h1 z hz)
  have hch : ∀ k : NonPluckerBlocks M'.blk, basePart M'.blk z ⟨k, F'.c k⟩ ≠ 0 := fun k h0 => hG'.1 k (by
    show mConeMap _ (X _) = 0
    simp [mConeMap, h0])
  obtain ⟨c₁, hc₁, hcb⟩ : ∃ c₁ : K' → ℂ, (∀ k, c₁ k ≠ 0) ∧
      ∀ k : NonPluckerBlocks M'.blk, c₁ k.1 * basePart M'.blk z ⟨k, F'.c k⟩ = 1 := by
    refine ⟨fun k => if hk : ∀ p, M'.blk p ≠ some k then (basePart M'.blk z ⟨⟨k, hk⟩, F'.c ⟨k, hk⟩⟩)⁻¹ else 1,
      fun k => ?_, fun k => ?_⟩
    · by_cases hk : ∀ p, M'.blk p ≠ some k
      · simp only [dif_pos hk]
        exact inv_ne_zero (hch ⟨k, hk⟩)
      · simp only [dif_neg hk]
        exact one_ne_zero
    · simp only [dif_pos k.2]
      exact inv_mul_cancel₀ (hch k)
  let z₁ : (Σ k, ι' k) → ℂ := fun q => c₁ q.1 * z q
  have hz₁ : z₁ ∈ mcPts (mCoordIdeal y') :=
    mcPts_smul (CoordinateConeArithVar.isMultiHomogIdeal y') c₁ hc₁ hz
  have hb₁ : basePart M'.blk z₁ = fun q => (fun k : NonPluckerBlocks M'.blk => c₁ k.1) q.1 * basePart M'.blk z q := rfl
  have hI : mCoordIdeal (basePart M'.blk z₁) = mCoordIdeal (basePart M'.blk z) := by
    rw [hb₁]
    exact StepW.TorusAct.mCoordIdeal_torus (ι := baseIdx ι' M'.blk) (fun k : NonPluckerBlocks M'.blk => c₁ k.1)
      (fun k => hc₁ k.1) (basePart M'.blk z)
  have hG₁ : M'.GoodAt F' (mCoordIdeal (basePart M'.blk z₁)) := by rw [hI]; exact hG'
  have hnorm : ∀ k, basePart M'.blk z₁ ⟨k, F'.c k⟩ = 1 := hcb
  obtain ⟨h, hh⟩ := (h3 F' hF' z₁ (h1 z₁ hz₁) hG₁ hnorm).1 hz₁
  have hv := GlobalTheory.T.flag_cover_base_point_maps_to_points K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv _ (h1 z₁ hz₁)
  obtain ⟨F, hF, hG⟩ := g2 _ hv
  obtain ⟨z₀, ho, hb, hfl⟩ := himg z₁ ⟨c₁, hc₁, rfl⟩ F' F hF' hF hG₁ hG h hh
  obtain ⟨cw, hcw, hzw⟩ := ho
  have hz0 : ∀ k, ∃ i, z₀ ⟨k, i⟩ ≠ 0 := fun k => by
    obtain ⟨i, hi⟩ := hw.1 k
    exact ⟨i, by rw [hzw]; exact mul_ne_zero (hcw k) hi⟩
  have hblk : ∀ kk : K ⊕ K', ∃ (e : Φ') (s : Sum.elim ι ι' kk → Φ') (t : ℂ), e ≠ 0 ∧ t ≠ 0 ∧ ∀ i,
      pairV (transPt Cv) y' ⟨kk, i⟩ = e * s i ∧ IsValueAt y' (s i) z₁ (t * pairV z₀ z₁ ⟨kk, i⟩) := by
    rintro (k | k)
    · by_cases hk : ∀ p, M.blk p ≠ some k
      · exact GlobalTheory.T.flag_cover_base_block_value K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv z₁ z₀ ⟨k, hk⟩ hz₁ hb
      · obtain ⟨p, hp⟩ : ∃ p, M.blk p = some k := by simpa using hk
        exact GlobalTheory.T.flag_cover_frames_lift_point K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv z₁ z₀ F' F h p k hz₁ hF' hF hG₁ hG hh hfl hb hp
    · obtain ⟨c, hc⟩ := hz₁.1 k
      obtain ⟨hy0, hval⟩ := GlobalTheory.T.coordinate_ratio_value_at_point K' ι' Φ' y' z₁ k c hz₁ hc
      exact ⟨y' ⟨k, c⟩, fun i => y' ⟨k, i⟩ / y' ⟨k, c⟩, (z₁ ⟨k, c⟩)⁻¹, hy0, inv_ne_zero hc,
        fun i => ⟨(mul_div_cancel₀ _ hy0).symm, hval i⟩⟩
  choose e s t he ht hs using hblk
  have hnz : ∀ kk : K ⊕ K', ∃ i : Sum.elim ι ι' kk, pairV z₀ z₁ ⟨kk, i⟩ ≠ 0 := by
    rintro (k | k)
    · exact hz0 k
    · exact hz₁.1 k
  have hpt := GlobalTheory.T.scaled_coordinates_value_at_point (K ⊕ K') (Sum.elim ι ι') K' ι' Φ' (pairV (transPt Cv) y') y' z₁ (pairV z₀ z₁) e
    (fun q => s q.1 q.2) t hz₁ hnz he ht (fun q => (hs q.1 q.2).1) (fun q => (hs q.1 q.2).2)
  have hsm := mcPts_smul (CoordinateConeArithVar.isMultiHomogIdeal (pairV (transPt Cv) y'))
    (Sum.elim (fun k => (cw k)⁻¹) fun k => (c₁ k)⁻¹)
    (by
      rintro (k | k)
      · exact inv_ne_zero (hcw k)
      · exact inv_ne_zero (hc₁ k)) hpt
  convert hsm using 1
  funext ⟨kk, i⟩
  rcases kk with k | k
  · show w ⟨k, i⟩ = (cw k)⁻¹ * z₀ ⟨k, i⟩
    rw [hzw]
    exact (inv_mul_cancel_left₀ (hcw k) _).symm
  · show z ⟨k, i⟩ = (c₁ k)⁻¹ * (c₁ k * z ⟨k, i⟩)
    exact (inv_mul_cancel_left₀ (hc₁ k) _).symm
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph
