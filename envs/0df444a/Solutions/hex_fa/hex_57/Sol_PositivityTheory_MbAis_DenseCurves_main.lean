-- Prove2me | solution 1 for PositivityTheory.MbAis.DenseCurves.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:03:04.63666+00:00
-- url     : https://prove2.me/submissions/e53e4ec1-e501-4528-8836-53a543e3fa32

import Mathlib
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
import Definitions.hex_7f.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiSymmetry_EqMapSymm
import Theorems.hex_bd.hex_a0.Thm_PositivityTheory_MbAis_DenseCurves_eq_map_symm
import Theorems.hex_0f.hex_fd.Thm_CoverDenseAlt_chartDehom_full
import Theorems.hex_46.hex_ae.Thm_CoverDenseAlt_heightRecR_full
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_93.hex_c5.Thm_P2M_CoverDenseAlt_Rename__arithVar_map_3f488066e01c
import Theorems.hex_1b.hex_8c.Thm_P2M_CoverDenseAlt_Rename__degC_map_20d9d0f47bef
import Theorems.hex_e5.hex_6e.Thm_P2M_CoverDenseAlt_Rename__homog_ren_3b06bf368d3f
import Theorems.hex_cc.hex_9a.Thm_P2M_CoverDenseAlt_Rename__recR_map_c3510e77ff67
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_d3.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_CentredPlacesFinite_proof_7e77234db36e
import Theorems.hex_fe.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_CentredRingNormal_proof_59dfb657f8a1
import Theorems.hex_69.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_70.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_full_3873dd5de88d
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_13.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HeightRecR_proof_a841a96c8521
import Theorems.hex_3a.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_LocalLengthPlaces_proof_9bbe390c61fc
import Theorems.hex_c1.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_LocalNormalIndex_proof_08b3da129d33
import Theorems.hex_48.hex_12.Thm_P2M_GroundTheory_Heights__Heights_LocalQuotCard_proof_7bdafcd4f747
import Theorems.hex_30.hex_56.Thm_P2M_GroundTheory_Heights__Heights_LocalQuotCentred_proof_5c3e45083b88
import Theorems.hex_2e.hex_12.Thm_P2M_GroundTheory_Heights__Heights_NefOnFibresRelabel_proof_2c46a00adf28
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_87.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_OrbitArchSum_proof_14c23807f426
import Theorems.hex_eb.hex_24.Thm_P2M_GroundTheory_Heights__Heights_OrbitCenterChart_proof_1f94beccc246
import Theorems.hex_59.hex_db.Thm_P2M_GroundTheory_Heights__Heights_OrbitCenterDivSupp_proof_97dfa6988be4
import Theorems.hex_47.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_OrbitCenterLe_proof_d615c0dd3482
import Theorems.hex_00.hex_28.Thm_P2M_GroundTheory_Heights__Heights_OrbitCenterMemIff_proof_db33ff138902
import Theorems.hex_26.hex_77.Thm_P2M_GroundTheory_Heights__Heights_OrbitCenterPrime_proof_c5f189664a96
import Theorems.hex_45.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_OrbitCenterZero_proof_f29a9d7c5910
import Theorems.hex_03.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartDehom_proof_5752e0869c09
import Theorems.hex_f6.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMax_proof_0dbe8c9f4719
import Theorems.hex_78.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMult_proof_2a224c961c15
import Theorems.hex_e3.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartResidue_proof_28fdecb34b79
import Theorems.hex_df.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartTerm_proof_3ffb6efa3e38
import Theorems.hex_92.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_OrbitConjSum_proof_c8390b6af435
import Theorems.hex_90.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_full_3c2dbdc5d679
import Theorems.hex_b7.hex_14.Thm_P2M_GroundTheory_Heights__Heights_OrbitDegreeRatio_proof_743727a467e5
import Theorems.hex_c9.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_OrbitDegree_full_f938816fbbe2
import Theorems.hex_72.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_OrbitDivVertical_proof_66147d14edd8
import Theorems.hex_3d.hex_af.Thm_P2M_GroundTheory_Heights__Heights_OrbitFiniteSum_proof_20ad3bfa0b43
import Theorems.hex_e8.hex_58.Thm_P2M_GroundTheory_Heights__Heights_OrbitLocalSum_proof_7d04b33757f3
import Theorems.hex_97.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_PlaceCentredSum_proof_de740c219372
import Theorems.hex_44.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_PlacesRingQuot_proof_69e5e1b0483c
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df
import Theorems.hex_9c.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_SubringPrimeMaximal_proof_6f25c325f70e
import Theorems.hex_f1.hex_98.Thm_P2M_GroundTheory_Heights__Heights_eval_smul_of_isMultiHomog_7fd770823138
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e
import Theorems.hex_99.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_mem_points_iff_le_orbitIdeal_894653e45a73
import Theorems.hex_7f.hex_51.Thm_P2M_GroundTheory_Heights__Heights_zariskiDense_iff_orbitIdeal_c5276589b00e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open PositivityTheory PositivityTheory.MbAis PositivityTheory.MbAis.DenseCurves
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo CoverDenseAlt.Rename₂ CoverDenseAlt.HtF
open GroundTheory.Heights₂.Heights (blockIdx Cone BlockNonzero orbitIdeal ArithVariety chartMonomial)
namespace PositivityTheory.MbAis.DenseCurves
theorem _root_.solution : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet.DenseBoundedHeight.Statement := by
  intro K _ ι _ I P D H hI hP hH hHa
  classical
  haveI : Nonempty K := hP.1
  let n : K → ℕ := fun k ↦ Fintype.card (ι k) - 1
  have hn : ∀ k, Fintype.card (ι k) = n k + 1 := fun k ↦ by
    obtain ⟨i, -⟩ := hP.2.1.2.2 k
    have : 0 < Fintype.card (ι k) := Fintype.card_pos_iff.2 ⟨i⟩
    simp only [n]
    omega
  let e : ∀ k, ι k ≃ blockIdx n k := fun k ↦ Fintype.equivFinOfCardEq (hn k)
  let Pv : ArithVariety n := CoverDenseAlt.Dense0.var e hP
  have hPv : Pv.ideal = P.map (ren e) := rfl
  obtain ⟨S, C₀, hS, hdense, hC₀⟩ := GroundTheory.Heights₂.Heights.DenseBoundedHeight.main K n Pv
  let B' : GroundTheory.Heights₂.Heights.HermLine n := toNum e H hH
  obtain ⟨m, C₁, hC₁⟩ := GroundTheory.Heights₂.Heights.HeightComparison.main K n Pv B'
  refine ⟨m * C₀ + C₁, {W | ∃ x ∈ S, W.map (ren e) = orbitIdeal x}, ?_, ?_⟩
  · rintro f ⟨a, ha⟩ hfP
    have hdens := (GroundTheory.Heights₂.Heights.zariskiDense_iff_orbitIdeal Pv S).mp hdense
    obtain ⟨W', ⟨x, hx, rfl⟩, hW'⟩ := hdens (ren e f) ⟨a, homog_ren e ha⟩
      (fun h ↦ hfP ((GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren e) P f).mp h))
    refine ⟨(orbitIdeal x).map (ren fun k ↦ (e k).symm), ⟨x, hx, ?_⟩, fun h ↦ hW' ?_⟩
    · ext g
      have h1 : g = ren e (ren (fun k ↦ (e k).symm) g) := ((ren e).apply_symm_apply g).symm
      rw [h1, GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren e),
        GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren fun k ↦ (e k).symm), ← h1]
    · have h1 : f = ren (fun k ↦ (e k).symm) (ren e f) := ((ren e).symm_apply_apply f).symm
      rw [h1] at h
      exact (GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren fun k ↦ (e k).symm) _ _).mp h
  · rintro W ⟨x, hxS, hWx⟩
    have hxP := hS hxS
    have hx : BlockNonzero x := hxP.1
    have hW : IsArithVar W 1 := by
      rw [eq_map_symm e hWx]
      exact arithVar_map _ (GroundTheory.Heights₂.Heights.OrbitCurve.full K n x hx)
    have hPW : P ≤ W := fun f hf ↦ by
      rw [← GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren e) W f, hWx]
      exact ((GroundTheory.Heights₂.Heights.mem_points_iff_le_orbitIdeal Pv x).mp hxP).2
        ((GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren e) P f).mpr hf)
    refine ⟨hW, hPW, ?_⟩
    have hdeg' : degC (ι := blockIdx n) (orbitIdeal x) = degC W := by rw [← hWx, degC_map]
    have hdegN : 0 < degC W := hdeg' ▸ GroundTheory.Heights₂.Heights.OrbitDegree.full K n x hx
    have hdeg : (0 : ℝ) < degC W := by exact_mod_cast hdegN
    have hfin : Finite (GroundTheory.Heights₂.Heights.projPts W) := (Nat.card_pos_iff.mp hdegN).2
    obtain ⟨c, hc⟩ := GroundTheory.Heights₂.Heights.exists_chart hx
    let d : K → ℕ := fun _ ↦ 1
    have hd : ∀ k, H.a k = d k := fun k ↦ by simp [hHa, d]
    have hsec := GroundTheory.Heights₂.Heights.isSectionOn_chartMonomial B' x c hc d hd
    have hhom : IsMultiHomog (ι := blockIdx n) (chartMonomial c d) d :=
      (GroundTheory.Heights₂.Heights.geoMultiHomog_iff _ d).mpr
        (GroundTheory.Heights₂.Heights.isWeightedHomogeneous_chartMonomial c d)
    obtain ⟨s, hs⟩ := (ren e).surjective (chartMonomial c d)
    have hsh : IsMultiHomog s d := by
      have h1 : s = ren (fun k ↦ (e k).symm) (chartMonomial c d) := by
        rw [← hs]
        exact ((ren e).symm_apply_apply s).symm
      rw [h1]
      exact homog_ren _ hhom
    have hsW : s ∉ W := by
      rw [← GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren e), hs, hWx]
      exact GroundTheory.Heights₂.Heights.chartMonomial_notMem_orbitIdeal x c hc d
    have hL : ∀ j : Fin 0, IsSmoothHerm ((Fin.elim0 : Fin 0 → HermLine ι) j) := fun j ↦ j.elim0
    have hsnoc : (Fin.snoc (Fin.elim0 : Fin 0 → HermLine ι) H : Fin 1 → _) = ![H] := by
      funext i
      fin_cases i
      rfl
    have h := hI.2.2 W 0 Fin.elim0 H s d hW hL hH hd hsh hsW
    rw [hsnoc] at h
    have h3 := CoverDenseAlt.heightRecR_full K n (fun _ _ _ ↦ 0) B' x _ hx hsec
    have h4 := recR_map e I (fun _ _ _ ↦ 0) W hW.2.1.2.1 hfin H B'.toGeo s
      (by
        intro t z ht _
        rw [hs, logNorm, logNorm, B'.toGeo.smul t z ht,
          GroundTheory.Heights₂.Heights.eval_smul_of_isMultiHomog _ d hhom t z, norm_mul, norm_prod]
        have hd' : ∀ k, B'.toGeo.a k = d k := hd
        simp only [hd', zpow_natCast, norm_pow]
        rw [mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦
          pow_ne_zero _ (norm_ne_zero_iff.mpr (ht k)))])
      (fun z hz ↦ B'.toGeo_h_of_blockNonzero
        ((GroundTheory.Heights₂.Heights.blockNonzero_unflatCone_iff z).2 hz))
      (by
        rw [hs, hWx]
        exact GroundTheory.Heights₂.Heights.OrbitDivVertical.proof K n B' x _ hx hsec)
      (by
        rw [hs, hWx]
        exact fun V hV c₁ c₂ h₁ h₂ ↦ (CoverDenseAlt.chartDehom_full K n B' x _ hx hsec V hV c₁ c₂ h₁ h₂).2)
    rw [hs, hWx, h3, hdeg'] at h4
    have hval : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet.height I H W =
        GroundTheory.Heights₂.Heights.height B' x := by
      unfold GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet.height
      rw [h, ← h4, mul_div_cancel_left₀ _ hdeg.ne']
    rw [hval]
    have h1 := hC₁ x hxP
    have h2 : (m : ℝ) * GroundTheory.Heights₂.Heights.height (GroundTheory.Heights₂.Heights.HermLine.standard n) x ≤
        m * C₀ := mul_le_mul_of_nonneg_left (hC₀ x hxS) (Nat.cast_nonneg _)
    have h5 := le_abs_self (GroundTheory.Heights₂.Heights.height B' x)
    linarith
end PositivityTheory.MbAis.DenseCurves
