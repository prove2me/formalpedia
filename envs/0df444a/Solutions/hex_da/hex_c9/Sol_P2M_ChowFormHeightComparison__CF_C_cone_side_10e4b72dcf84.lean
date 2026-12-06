-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_C_cone_side_10e4b72dcf84
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:47:31.10193+00:00
-- url     : https://prove2.me/submissions/cd5fd3ca-9cab-40be-be4c-96491772de29

import Definitions.hex_c8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Assembly
import Definitions.hex_34.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMeetNull
import Definitions.hex_f6.hex_4c.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesOfMemSupport
import Theorems.hex_c2.hex_9d.Thm_P2M_ChowFormHeightComparison__CF_C_coneBall_subset_a3b375020f7d
import Theorems.hex_34.hex_ae.Thm_P2M_ChowFormHeightComparison__CF_C_hausdorffMeasure_zero_4ebfeb1c009a
import Theorems.hex_15.hex_d0.Thm_P2M_ChowFormHeightComparison__CF_C_mem_minimalPrimes_of_mem_support_866c950ac534
import Theorems.hex_36.hex_0f.Thm_P2M_ChowFormHeightComparison__CF_C_setIntegral_finset_biUnion_ae_f8c9cd647307
import Theorems.hex_b2.hex_27.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_full_04ca286dcc8a
import Theorems.hex_9b.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_AreaMultiplicityWeight_proof_f6b8c938b125
import Theorems.hex_9e.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_BaseChangeAvoid_comap_eq_of_mem_minimalPrimes_4b21b6da26c6
import Theorems.hex_d0.hex_41.Thm_P2M_GroundTheory_Heights__Heights_BaseChangeAvoid_proof_7cc393463f22
import Theorems.hex_1a.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_ChartZeroTrdeg_proof_f55e1ea06ef3
import Theorems.hex_ac.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBaseChange_proof_7d9525206e4b
import Theorems.hex_be.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExtend_proof_14040d77a0cf
import Theorems.hex_9a.hex_11.Thm_P2M_GroundTheory_Heights__Heights_ChowFormReduced_proof_of_prime_separate_2a74ccfe0360
import Theorems.hex_fe.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_ConeBallFinite_proof_a68a291609d2
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_e2.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ConeFibreDegree_full_485787ef1c0e
import Theorems.hex_ac.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_ConeFiniteFibreDim_proof_905ae11107c4
import Theorems.hex_79.hex_34.Thm_P2M_GroundTheory_Heights__Heights_ConeFsLogIntegrable_proof_f583b043a7ab
import Theorems.hex_d5.hex_24.Thm_P2M_GroundTheory_Heights__Heights_ConeGraphCover_proof_f3201e462c5d
import Theorems.hex_78.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_proof_0af09eb068df
import Theorems.hex_0f.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_ConeJacMeasurable_proof_d10b79c0fe5d
import Theorems.hex_cb.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ConeKrullDimLe_proof_c1f5f4470879
import Theorems.hex_cb.hex_34.Thm_P2M_GroundTheory_Heights__Heights_ConeMassOfFibre_of_open_6f5a63e96ddd
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_ConeMeetNull_null_of_mem_not_mem_360c3fd12496
import Theorems.hex_1a.hex_12.Thm_P2M_GroundTheory_Heights__Heights_ConeMeetNull_proof_2706e04a8a9e
import Theorems.hex_f5.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_ConeSlabBound_full_532ab7daf3e5
import Theorems.hex_2e.hex_61.Thm_P2M_GroundTheory_Heights__Heights_ConeSmoothLocalGraph_proof_f25eb5df3510
import Theorems.hex_b9.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ConeTangentDim_proof_fd72e607a545
import Theorems.hex_f6.hex_76.Thm_P2M_GroundTheory_Heights__Heights_ConormalGenerationGeneric_proof_f41f288e0b9b
import Theorems.hex_eb.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FormsThroughPoint_proof_68a02debceab
import Theorems.hex_97.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FrameJacobianGeneric_proof_1ca593bfb056
import Theorems.hex_ae.hex_59.Thm_P2M_GroundTheory_Heights__Heights_GraphAreaFibre_proof_474689c51549
import Theorems.hex_2a.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_GraphAreaHolomorphic_full_bab68ef35b00
import Theorems.hex_26.hex_40.Thm_P2M_GroundTheory_Heights__Heights_GraphAreaIntegral_proof_d778110fc310
import Theorems.hex_86.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HolomorphicImplicitGraph_proof_32f8f2cccda3
import Theorems.hex_91.hex_28.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_full_d425e65cb7d3
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_IncIdealNeBotDim_proof_cbacdacd929b
import Theorems.hex_49.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_full_6783f27ff1f2
import Theorems.hex_7f.hex_58.Thm_P2M_GroundTheory_Heights__Heights_IncIdealSeparate_proof_d29a97c00fa0
import Theorems.hex_09.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IncidenceZeroLocus_proof_d2bcebd65e98
import Theorems.hex_14.hex_54.Thm_P2M_GroundTheory_Heights__Heights_JacobianRankGeneric_proof_63329d51f704
import Theorems.hex_b3.hex_93.Thm_P2M_GroundTheory_Heights__Heights_KernelProjMeasurable_proof_63aa1cdc1b32
import Theorems.hex_88.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_NullSmaller_full_3a48c1382c30
import Theorems.hex_35.hex_30.Thm_P2M_GroundTheory_Heights__Heights_PolyLocalGenerators_proof_538c5ddaf450
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_6e.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_TangentGaussInvariant_proof_075d9f73ece7
import Theorems.hex_4a.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_TangentJacComp_proof_e66001b4f48a
import Theorems.hex_8f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_TangentJacCompress_proof_6c5bd3592131
import Theorems.hex_60.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_ThroughPointIncIdeal_proof_d6fd7d5191ac
import Theorems.hex_7d.hex_01.Thm_P2M_GroundTheory_Heights__Heights_ThroughTwoPointsTrdeg_proof_bf279ae3b422
import Theorems.hex_84.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_TrdegAdjoinLe_proof_6070abacc8b1
import Theorems.hex_18.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_TrdegBaseAlgebraic_proof_34b56b7c9572
import Theorems.hex_81.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ZeroLocusDimH_proof_0dafe800e45e
import Theorems.hex_11.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_fundCycle_apply_of_isRadical_cfa81f886234
import Theorems.hex_df.hex_27.Thm_P2M_GroundTheory_Heights__Heights_measurableSet_coneBall_4b3833b98430
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
theorem BaseChangeAvoid.full : BaseChangeAvoid.Statement :=
  BaseChangeAvoid.proof
end GroundTheory.Heights₂.Heights
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
theorem ChowFormBaseChange.full : ChowFormBaseChange.Statement :=
  (ChowFormBaseChange.proof
    RadicalBaseChange.proof
    (ChowFormExtend.proof RadicalBaseChange.proof)
    (ChowFormReduced.proof_of_prime_separate
      IncIdealPrime.full
      (IncIdealSeparate.proof
        IncidenceZeroLocus.proof
        (FormsThroughPoint.proof
          IncidenceZeroLocus.proof
          ThroughPointIncIdeal.proof
          (ChartZeroTrdeg.proof AffineChartTrdeg.full)
          (ThroughTwoPointsTrdeg.proof TrdegAdjoinLe.proof)
          TrdegBaseAlgebraic.proof)
        (IncIdealNeBotDim.proof IncIdealDim.full))))
end GroundTheory.Heights₂.Heights
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
theorem ConeMassOfFibre.full : ConeMassOfFibre.Statement :=
  (ConeMassOfFibre.of_open
    ConeFiniteFibreDim.proof
    (ConeGraphCover.proof
      ConeFiniteFibreDim.proof
      (ConeTangentDim.proof
        (ConeKrullDimLe.proof ConeFiniteFibreDim.proof)
        NullSmaller.full
        (FrameJacobianGeneric.proof JacobianRankGeneric.proof ConormalGenerationGeneric.proof))
      (ConeSmoothLocalGraph.proof PolyLocalGenerators.proof HolomorphicImplicitGraph.proof))
    (ConeJacMeasurable.proof TangentJacCompress.proof KernelProjMeasurable.proof)
    (ConeTangentDim.proof
      (ConeKrullDimLe.proof ConeFiniteFibreDim.proof)
      NullSmaller.full
      (FrameJacobianGeneric.proof JacobianRankGeneric.proof ConormalGenerationGeneric.proof))
    (GraphAreaFibre.proof
      (GraphAreaIntegral.proof GraphAreaHolomorphic.full)
      TangentJacComp.proof
      AreaMultiplicityWeight.proof)
    TangentGaussInvariant.proof)
end GroundTheory.Heights₂.Heights
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
theorem ConeIntegralMass.full : ConeIntegralMass.Statement :=
  (ConeIntegralMass.proof ConeFibreDegree.full ConeMassOfFibre.full)
end GroundTheory.Heights₂.Heights
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
theorem ConeBallFinite.full : ConeBallFinite.Statement :=
  (ConeBallFinite.proof ConeIntegralMass.full)
end GroundTheory.Heights₂.Heights
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
theorem ConeFsLogIntegrable.full : ConeFsLogIntegrable.Statement :=
  (ConeFsLogIntegrable.proof ConeBallFinite.full ConeSlabBound.full)
end GroundTheory.Heights₂.Heights
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {n : ℕ}
theorem solution {K : Type} [Field K] [NumberField K] {e : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsProjPrime I) {f : MvPolynomial (Fin (e + 1) × Fin n) K} (hf : IsChowForm I (e + 1) f) (σ : K →+* ℂ)
    (h : HermNorm n) {u : Fin n → K} (hu : linForm u ∉ I) :
    e + 1 ≤ n ∧
    IntegrableOn (fun y => fsLog h (fun k => σ (u k)) (h.pointOf y)) (coneBall h (I.map (MvPolynomial.map σ)))
      (Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) ∧
    cycleIntegral h (fundCycle (I.map (MvPolynomial.map σ))) e (fsLog h fun k => σ (u k)) =
      coneIntegral h (I.map (MvPolynomial.map σ)) e (fsLog h fun k => σ (u k)) ∧
    ∀ q : MvPolynomial (Fin n) K, q ∉ I → Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)
      (coneBall h (I.map (MvPolynomial.map σ)) ∩ {y | eval (h.pointOf y) (MvPolynomial.map σ q) = 0}) = 0 := by
  classical
  have hp := hI.isPrime
  have hDim : ConeDimOfChowForm.Statement := ConeDimOfChowForm.proof IncIdealDim.full IncIdealPrime.full
  have hrad : (I.map (MvPolynomial.map σ)).IsRadical := RadicalBaseChange.proof K ℂ σ _ I hp.isRadical
  obtain ⟨hproj, c, -, g, hg, -⟩ := ChowFormBaseChange.full K n (e + 1) I f σ hI hf
  have hav := BaseChangeAvoid.full K n I u σ hI hu
  set J := I.map (MvPolynomial.map σ) with hJ
  set S := (fundCycle J).support with hS
  set μ := Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ) (X := EuclideanSpace ℂ (Fin n)) with hμ
  have hdimW : ∀ W ∈ S, ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ W) ≤ ((e + 1 : ℕ) : WithBot ℕ∞) :=
    fun W hW => (hDim ℂ n (e + 1) W (g W) (hproj W hW) (hg W hW)).le
  have hJW : ∀ W ∈ S, J ≤ W := fun W hW => (mem_minimalPrimes_of_mem_support hW).1.2
  have hae : coneBall h J =ᵐ[μ] ⋃ W ∈ S, coneBall h W := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) (hausdorffMeasure_zero e), ?_⟩
    · rcases coneBall_subset h hrad hy.1 with h0 | h1
      · exact h0
      · exact absurd h1 hy.2
    · have hsub : (⋃ W ∈ S, coneBall h W) ⊆ coneBall h J :=
        Set.iUnion₂_subset fun W hW y (hy : y ∈ coneBall h W) =>
          (⟨hy.1, fun q hq => hy.2 q (hJW W hW hq)⟩ : y ∈ coneBall h J)
      rw [Set.sdiff_eq_empty.2 hsub, measure_empty]
  have hint : ∀ W ∈ S, IntegrableOn (fun y => fsLog h (fun k => σ (u k)) (h.pointOf y)) (coneBall h W) μ :=
    fun W hW => ConeFsLogIntegrable.full n e h W (g W) _ (hproj W hW) (hg W hW) (hav W hW)
  have key := setIntegral_finset_biUnion_ae (μ := μ) (f := fun y => fsLog h (fun k => σ (u k)) (h.pointOf y)) S
    (fun W _ => measurableSet_coneBall h W)
    (fun W hW W' hW' hne => ConeMeetNull.proof ZeroLocusDimH.proof n e h W W' (hproj W hW).isPrime
      (hproj W' hW').isPrime hne (hdimW W hW) (hdimW W' hW')) hint
  refine ⟨?_, ?_, ?_, fun q hq => ?_⟩
  · have h1 := (hDim K n (e + 1) I f hI hf).ge.trans (ringKrullDim_quotient_le I)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at h1
    exact_mod_cast h1
  · exact (integrableOn_finset_iUnion.2 hint).congr_set_ae hae
  · unfold cycleIntegral
    rw [Finset.sum_congr rfl fun W hW => by rw [fundCycle_apply_of_isRadical hrad hW, Nat.cast_one, one_mul]]
    unfold coneIntegral
    rw [← Finset.sum_div]
    congr 1
    change ∑ W ∈ S, ∫ y in coneBall h W, fsLog h (fun k => σ (u k)) (h.pointOf y) ∂μ =
      ∫ y in coneBall h J, fsLog h (fun k => σ (u k)) (h.pointOf y) ∂μ
    rw [setIntegral_congr_set hae, key]
  · have hsub : coneBall h J ∩ {y | eval (h.pointOf y) (MvPolynomial.map σ q) = 0} ⊆
        {0} ∪ ⋃ W ∈ S, coneBall h W ∩ coneBall h (Ideal.span {MvPolynomial.map σ q}) := by
      rintro y ⟨hy, hyq⟩
      rcases coneBall_subset h hrad hy with h0 | h1
      · exact Or.inl h0
      · obtain ⟨W, hW, hyW⟩ := Set.mem_iUnion₂.1 h1
        refine Or.inr (Set.mem_iUnion₂.2 ⟨W, hW, hyW, hy.1, fun r hr => ?_⟩)
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
        rw [map_mul, show eval (h.pointOf y) (MvPolynomial.map σ q) = 0 from hyq, mul_zero]
    refine measure_mono_null hsub (measure_union_null (hausdorffMeasure_zero e)
      ((measure_biUnion_null_iff S.countable_toSet).2 fun W hW => ?_))
    have := (hproj W hW).isPrime
    refine ConeMeetNull.null_of_mem_not_mem ZeroLocusDimH.proof h W _ (hdimW W hW) _
      (Ideal.mem_span_singleton_self _) fun hqW => hq ?_
    rw [← BaseChangeAvoid.comap_eq_of_mem_minimalPrimes σ I (mem_minimalPrimes_of_mem_support hW)]
    exact hqW
