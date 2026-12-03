-- Prove2me | solution 1 for CoverDenseAlt.intersection_number_eq_line_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:38:30.489043+00:00
-- url     : https://prove2.me/submissions/a6b03cf0-0c32-46e4-83f8-e72b2bd25b40

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Theorems.hex_b0.hex_40.Thm_CoverDenseAlt_HtF_stdLine_smooth
import Theorems.hex_3b.hex_25.Thm_CoverDenseAlt_HtF_tensor_smooth
import Theorems.hex_6c.hex_4d.Thm_CoverDenseAlt_HtF_lineHt_tensor
import Theorems.hex_63.hex_5e.Thm_CoverDenseAlt_HtF_height_toNum
import Theorems.hex_94.hex_a4.Thm_CoverDenseAlt_HtF_coordIdeal_eq
import Theorems.hex_0f.hex_fd.Thm_CoverDenseAlt_chartDehom_full
import Theorems.hex_46.hex_ae.Thm_CoverDenseAlt_heightRecR_full
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_93.hex_c5.Thm_P2M_CoverDenseAlt_Rename__arithVar_map_3f488066e01c
import Theorems.hex_1b.hex_8c.Thm_P2M_CoverDenseAlt_Rename__degC_map_20d9d0f47bef
import Theorems.hex_e5.hex_6e.Thm_P2M_CoverDenseAlt_Rename__homog_ren_3b06bf368d3f
import Theorems.hex_cc.hex_9a.Thm_P2M_CoverDenseAlt_Rename__recR_map_c3510e77ff67
import Theorems.hex_d3.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_CentredPlacesFinite_proof_7e77234db36e
import Theorems.hex_fe.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_CentredRingNormal_proof_59dfb657f8a1
import Theorems.hex_69.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd
import Theorems.hex_70.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_full_3873dd5de88d
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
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
import Theorems.hex_9c.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_SubringPrimeMaximal_proof_6f25c325f70e
import Theorems.hex_48.hex_15.Thm_P2M_GroundTheory_Heights__Heights_degC_eq_card_projPts_8b835b054292
import Theorems.hex_f1.hex_98.Thm_P2M_GroundTheory_Heights__Heights_eval_smul_of_isMultiHomog_7fd770823138
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open CoverDenseAlt.Rename₂ CoverDenseAlt.HtF
open GroundTheory.Heights₂.Heights (blockIdx flatCone unflatCone Cone BlockNonzero orbitIdeal coordField coordVec height
  blockNonzero_unflatCone_iff chartMonomial)
namespace CoverDenseAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (II : IntersectionSystem), IsIntersectionSystem II → ∀ W : Ideal (MRing ι), IsArithVar W 1 → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (w : (Σ k, ι k) → L), W = mCoordIdeal w ∧ w ∈ ptsOver L W ∧ ∀ A : HermLine ι, IsSmoothHerm A → II K ι W 1 ![A] / (degC W : ℝ) = lineHt A L w := by
  intro K _ ι _ II hII W hW
  classical
  obtain ⟨hK, ⟨-, hhomW, hrelW⟩, -, -⟩ := id hW
  haveI := hK
  obtain ⟨-, hadd, hrec⟩ : IsIntersectionFamily (II K ι) := hII K ι
  have hne : ∀ k, Nonempty (ι k) := fun k => let ⟨i, _⟩ := hrelW k; ⟨i⟩
  obtain ⟨n, hn⟩ : ∃ n : K → ℕ, ∀ k, Fintype.card (ι k) = n k + 1 :=
    ⟨fun k => Fintype.card (ι k) - 1, fun k => by
      have := Fintype.card_pos_iff.2 (hne k)
      show Fintype.card (ι k) = Fintype.card (ι k) - 1 + 1
      omega⟩
  obtain ⟨e⟩ : Nonempty (∀ k, ι k ≃ blockIdx n k) :=
    ⟨fun k => (Fintype.equivFin (ι k)).trans (finCongr (hn k))⟩
  obtain ⟨x, hx, hWx⟩ := GroundTheory.Heights₂.Heights.CurveIsOrbit.full K n (Ideal.map (ren e) W) (arithVar_map e hW)
  have hxc : ∀ k, ∃ i, x k i ≠ 0 := fun k => by
    by_contra h
    push_neg at h
    exact hx k (funext h)
  choose c hc using hxc
  have hdeg : degC W = degC (orbitIdeal x) := by rw [← hWx, degC_map]
  have hdpos : 0 < degC W := hdeg ▸ GroundTheory.Heights₂.Heights.OrbitDegree.full K n x hx
  have hfin : Finite (GroundTheory.Heights₂.Heights.projPts W) :=
    Nat.finite_of_card_ne_zero (by rw [← GroundTheory.Heights₂.Heights.degC_eq_card_projPts]; omega)
  have hWeq : W = mCoordIdeal (pull e (flatCone (coordVec x))) := by
    ext f
    rw [coordIdeal_eq e x f, ← hWx]
    constructor
    · exact fun h => Ideal.mem_map_of_mem _ h
    · intro h
      rw [Ideal.mem_map_of_equiv] at h
      obtain ⟨g, hg, hge⟩ := h
      rwa [← (ren e).injective hge]
  have hwnz : ∀ k, ∃ i, pull e (flatCone (coordVec x)) ⟨k, i⟩ ≠ 0 := fun k =>
    ⟨(e k).symm (c k), fun h => hc k (by
      have h' := congrArg (fun y : coordField x => (y : AlgebraicClosure ℚ)) h
      simpa [pull, flatCone, coordVec] using h')⟩
  have hsnoc : ∀ B : HermLine ι, (Fin.snoc (Fin.elim0 : Fin 0 → HermLine ι) B : Fin 1 → HermLine ι) = ![B] :=
    fun B => by
      funext i
      fin_cases i
      rfl
  have key : ∀ A : HermLine ι, IsSmoothHerm A → ∀ a : K → ℕ, (∀ k, A.a k = a k) →
      II K ι W 1 ![A] = degC W * lineHt A (coordField x) (pull e (flatCone (coordVec x))) := by
    intro A hA a ha
    have hsec : IsSectionOn (orbitIdeal x) (toNum e A hA).toGeo (chartMonomial c a) :=
      GroundTheory.Heights₂.Heights.isSectionOn_chartMonomial (toNum e A hA) x c hc a ha
    obtain ⟨a0, ha0, hhom', hnot'⟩ := id hsec
    obtain ⟨s, hsdef⟩ : ∃ s : MRing ι, s = ren (fun k => (e k).symm) (chartMonomial c a) := ⟨_, rfl⟩
    have hid : (⇑(Equiv.sigmaCongrRight e) ∘ ⇑(Equiv.sigmaCongrRight fun k => (e k).symm)) = id :=
      funext fun p => by simp
    have hs : ren e s = chartMonomial c a := by
      rw [hsdef, ren_apply, ren_apply, rename_rename, hid, rename_id]
      rfl
    have hsW : s ∉ W := by
      intro hmem
      apply hnot'
      rw [← hWx, ← hs]
      exact Ideal.mem_map_of_mem _ hmem
    have hhom : IsMultiHomog s a0 := by
      rw [hsdef]
      exact homog_ren _ hhom'
    have h0 : II K ι W 1 ![A] = recR (II K ι) W Fin.elim0 A s := by
      have := hrec W 0 Fin.elim0 A s a0 hW (fun j => j.elim0) hA ha0 hhom hsW
      simpa only [hsnoc] using this
    have h1 : ∀ (c' : K → ℂ) (z : (k : K) × blockIdx n k → ℂ), (∀ k, c' k ≠ 0) →
        z ∈ mcPts (Ideal.map (ren e) W) →
        (logNorm (toNum e A hA).toGeo (ren e s) fun p => c' p.fst * z p) =
          logNorm (toNum e A hA).toGeo (ren e s) z := by
      intro c' z hc' _
      rw [hs]
      unfold logNorm
      have hprod : (∏ k, ‖c' k‖ ^ ((toNum e A hA).toGeo.a k)) = ∏ k, ‖c' k‖ ^ a0 k :=
        Finset.prod_congr rfl fun k _ => by rw [ha0 k, zpow_natCast]
      have hpos : (∏ k, ‖c' k‖ ^ a0 k) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hc' k))
      rw [GroundTheory.Heights₂.Heights.eval_smul_of_isMultiHomog _ a0 hhom' c' z,
        (toNum e A hA).toGeo.smul c' z hc', hprod, norm_mul, norm_prod]
      simp only [norm_pow]
      rw [mul_div_mul_left _ _ hpos]
    have h2 : ∀ z : (k : K) × blockIdx n k → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
        (toNum e A hA).toGeo.h z = A.h (pull e z) := by
      intro z hz
      rw [GroundTheory.Heights₂.Heights.HermLine.toGeo_h_of_blockNonzero (toNum e A hA)
        ((blockNonzero_unflatCone_iff z).2 hz)]
      rfl
    have h3 : ∀ V ∈ divSupp (Ideal.map (ren e) W) (ren e s), ¬IsHorizontal V := by
      intro V hV
      rw [hs, hWx] at hV
      exact GroundTheory.Heights₂.Heights.OrbitDivVertical.proof K n (toNum e A hA) x _ hx hsec V hV
    have h4 : ∀ V ∈ divSupp (Ideal.map (ren e) W) (ren e s), ∀ (c1 c2 : (k : K) → blockIdx n k),
        (∀ k, X ⟨k, c1 k⟩ ∉ V) → (∀ k, X ⟨k, c2 k⟩ ∉ V) →
        Nonempty (MRing (blockIdx n) ⧸ chartId V c1 ≃+* MRing (blockIdx n) ⧸ chartId V c2) := by
      intro V hV c1 c2 hc1 hc2
      rw [hs, hWx] at hV
      exact (CoverDenseAlt.chartDehom_full K n (toNum e A hA) x _ hx hsec V hV c1 c2 hc1 hc2).2
    rw [h0, ← recR_map e (II K ι) (II K (blockIdx n)) W hhomW hfin A (toNum e A hA).toGeo s h1 h2 h3 h4,
      hs, hWx, CoverDenseAlt.heightRecR_full K n (II K (blockIdx n)) (toNum e A hA) x _ hx hsec,
      height_toNum e A hA x, hdeg]
  refine ⟨coordField x, inferInstance, inferInstance, pull e (flatCone (coordVec x)), hWeq, ⟨hwnz, ?_⟩, ?_⟩
  · intro f hf
    have hf' : f ∈ mCoordIdeal (pull e (flatCone (coordVec x))) := hWeq ▸ hf
    have h0 : mConeMap (pull e (flatCone (coordVec x))) f = 0 := RingHom.mem_ker.1 hf'
    have key2 : (MvPolynomial.eval (fun _ : K => (1 : coordField x))).comp
        (mConeMap (pull e (flatCone (coordVec x)))).toRingHom =
        (aeval (pull e (flatCone (coordVec x)))).toRingHom :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun p => by simp [mConeMap]
    have h2 : MvPolynomial.eval (fun _ : K => (1 : coordField x)) (mConeMap (pull e (flatCone (coordVec x))) f) =
        aeval (pull e (flatCone (coordVec x))) f := RingHom.congr_fun key2 f
    have h3 : MvPolynomial.eval (fun _ : K => (1 : coordField x)) (mConeMap (pull e (flatCone (coordVec x))) f) = 0 := by
      rw [h0, map_zero]
    exact h2.symm.trans h3
  · intro A hA
    obtain ⟨m, hm⟩ : ∃ m : K → ℕ, m = fun k => (A.a k).natAbs := ⟨_, rfl⟩
    have hS : IsSmoothHerm (stdLine (ι := ι) m) := stdLine_smooth m
    have hAS : IsSmoothHerm (A.tensor (stdLine m)) := tensor_smooth hA hS
    have hnn : ∀ k, 0 ≤ A.a k + ((2 * m k : ℕ) : ℤ) := fun k => by
      rw [hm]
      push_cast
      linarith [neg_abs_le (A.a k), abs_nonneg (A.a k)]
    have e1 := key (A.tensor (stdLine m)) hAS (fun k => (A.a k + ((2 * m k : ℕ) : ℤ)).toNat)
      (fun k => (Int.toNat_of_nonneg (hnn k)).symm)
    have e2 := key (stdLine m) hS (fun k => 2 * m k) (fun k => rfl)
    have hadd' : II K ι W 1 ![A.tensor (stdLine m)] = II K ι W 1 ![A] + II K ι W 1 ![stdLine m] := by
      have := hadd W 0 Fin.elim0 A (stdLine m) hW (fun j => j.elim0) hA hS
      simpa only [hsnoc] using this
    have hl := lineHt_tensor A (stdLine m) (coordField x) (pull e (flatCone (coordVec x))) hwnz
    have hdne : (degC W : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
    rw [div_eq_iff hdne]
    linear_combination e1 - hadd' - e2 + (degC W : ℝ) * hl
end CoverDenseAlt
