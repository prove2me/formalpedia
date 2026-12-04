-- Prove2me | solution 1 for GlobalTheory.RowIndex.split_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:36.619209+00:00
-- url     : https://prove2.me/submissions/2b770ee6-92b6-4e5c-8468-00b6b111ce9e

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_6d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedDegreeOneOfNcardPlacesOver
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_35.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioProd
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_RightRegFund_map_mul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG MeasureTheory
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] (ι : E ≃+* E') {p : ℕ}
    (hp : p.Prime) (h : (Formalism.BasicNotions.placesOver E' p).ncard = Module.finrank ℚ E') :
    {v : HeightOneSpectrum (𝓞 E) | ((p : ℕ) : 𝓞 E) ∈ v.asIdeal}.ncard = Module.finrank ℚ E' ∧
    (Ideal.span {((p : ℕ) : 𝓞 E)}).IsRadical ∧
    ∀ v : HeightOneSpectrum (𝓞 E), ((p : ℕ) : 𝓞 E) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = p := by
  classical
  have hfr : Module.finrank ℚ E = Module.finrank ℚ E' := ι.toRatAlgEquiv.toLinearEquiv.finrank_eq
  set n := Module.finrank ℚ E' with hn
  set S := {v : HeightOneSpectrum (𝓞 E) | ((p : ℕ) : 𝓞 E) ∈ v.asIdeal} with hS
  let φ : 𝓞 E ≃+* 𝓞 E' := NumberField.RingOfIntegers.mapRingEquiv ι
  have hcount : S.ncard = n := by
    rw [← h]
    refine Set.ncard_congr (fun v _ => HeightOneSpectrum.equivOfRingEquiv φ v) ?_ ?_ ?_
    · intro v hv
      show (φ.symm : 𝓞 E' →+* 𝓞 E) ((p : ℕ) : 𝓞 E') ∈ v.asIdeal
      rw [map_natCast]
      exact hv
    · intro a c _ _ e
      exact (HeightOneSpectrum.equivOfRingEquiv φ).injective e
    · intro v' hv'
      refine ⟨(HeightOneSpectrum.equivOfRingEquiv φ).symm v', ?_,
        (HeightOneSpectrum.equivOfRingEquiv φ).apply_symm_apply v'⟩
      show (φ : 𝓞 E →+* 𝓞 E') ((p : ℕ) : 𝓞 E) ∈ v'.asIdeal
      rw [map_natCast]
      exact hv'
  have hnpos : 0 < n := Module.finrank_pos
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  set T := hfin.toFinset with hT
  have hTc : T.card = n := by rw [hT, ← Set.ncard_eq_toFinset_card S hfin, hcount]
  have hmemT : ∀ v, v ∈ T ↔ ((p : ℕ) : 𝓞 E) ∈ v.asIdeal := fun v => by simp [hT, hS]
  have hnorm : Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 E)}) = p ^ n := by
    rw [Ideal.absNorm_span_singleton]
    have e : ((p : ℕ) : 𝓞 E) = algebraMap ℤ (𝓞 E) (p : ℤ) := by simp
    rw [e, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hfr]
    simp
  have hdv : ∀ v ∈ T, Ideal.absNorm v.asIdeal ∣ p ^ n := by
    intro v hv
    rw [← hnorm]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 ((hmemT v).1 hv))
  choose! j hj using fun v (hv : v ∈ T) => (Nat.dvd_prime_pow hp).1 (hdv v hv)
  have hj1 : ∀ v ∈ T, 1 ≤ j v := by
    intro v hv
    by_contra h0
    have h00 : j v = 0 := by omega
    have h1 : Ideal.absNorm v.asIdeal = 1 := by rw [(hj v hv).2, h00, pow_zero]
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h1)
  have hcop : (T : Set (HeightOneSpectrum (𝓞 E))).Pairwise
      (Function.onFun IsCoprime (fun v : HeightOneSpectrum (𝓞 E) => v.asIdeal)) := by
    intro v _ w _ hvw
    show IsCoprime v.asIdeal w.asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal
      (fun e => hvw (HeightOneSpectrum.ext e))
  have hJ : ∏ v ∈ T, v.asIdeal = ⨅ v ∈ T, v.asIdeal := Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop
  have hle : Ideal.span {((p : ℕ) : 𝓞 E)} ≤ ∏ v ∈ T, v.asIdeal := by
    rw [hJ]
    refine le_iInf₂ fun v hv => ?_
    exact (Ideal.span_singleton_le_iff_mem _).2 ((hmemT v).1 hv)
  have hJn : Ideal.absNorm (∏ v ∈ T, v.asIdeal) = p ^ (∑ v ∈ T, j v) := by
    rw [map_prod, Finset.prod_congr rfl (fun v hv => (hj v hv).2), Finset.prod_pow_eq_pow_sum]
  have hsum_le : ∑ v ∈ T, j v ≤ n := by
    have h5 := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hnorm, hJn] at h5
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h5
  have hsum_ge : n ≤ ∑ v ∈ T, j v := by
    rw [← hTc, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hj1
  have hall : ∀ v ∈ T, j v = 1 := by
    have h5 := (Finset.sum_eq_sum_iff_of_le hj1).1 (by rw [← Finset.card_eq_sum_ones, hTc]; omega)
    exact fun v hv => (h5 v hv).symm
  have heq : Ideal.span {((p : ℕ) : 𝓞 E)} = ∏ v ∈ T, v.asIdeal := by
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 hle
    have h1 : Ideal.absNorm K = 1 := by
      have h5 := congrArg Ideal.absNorm hK
      rw [map_mul, hnorm, hJn, show ∑ v ∈ T, j v = n by omega] at h5
      have hp0 : 0 < p ^ n := pow_pos hp.pos _
      exact Nat.eq_of_mul_eq_mul_left hp0 (by rw [mul_one]; exact h5.symm)
    rw [hK, Ideal.absNorm_eq_one_iff.1 h1, Ideal.mul_top]
  refine ⟨hcount, ?_, ?_⟩
  · rw [heq, hJ]
    exact Ideal.isRadical_iInf _ fun v => Ideal.isRadical_iInf _ fun _ => v.isPrime.isRadical
  · intro v hv
    rw [(hj v ((hmemT v).2 hv)).2, hall v ((hmemT v).2 hv), pow_one]
end GlobalTheory.RowIndex
