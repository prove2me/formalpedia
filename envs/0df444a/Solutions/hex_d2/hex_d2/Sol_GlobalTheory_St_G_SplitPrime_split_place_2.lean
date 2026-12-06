-- Prove2me | solution 2 for GlobalTheory.St.G.SplitPrime.split_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:17.485478+00:00
-- url     : https://prove2.me/submissions/49b0635c-5e19-4086-b014-456239d1464c

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Theorems.hex_60.hex_2c.Thm_GlobalTheory_St_G_SplitPrime_ncard_base
import Theorems.hex_9f.hex_24.Thm_GlobalTheory_St_G_SplitPrime_exists_two
import Theorems.hex_5f.hex_11.Thm_GlobalTheory_St_G_SplitPrime_nonempty_splitCore
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_99.hex_80.Thm_Formalism_MainNotions_Gaps_LG_fm_card_residue
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ba.hex_48.Thm_Formalism_UG_P_tjcosets_hmax
import Theorems.hex_e2.hex_8e.Thm_Formalism_UG_P_tjcosets_mem_max
import Theorems.hex_9a.hex_6a.Thm_Formalism_UG_P_tjcosets_ne_zero
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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


section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem liesOver_span_of_natCast_mem_flag_measures {K : Type} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (Q : Ideal (𝓞 K)) [hQ : Q.IsPrime] (h : (p : 𝓞 K) ∈ Q) : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmax := span_natPrime_isMaximal p hp
  constructor
  refine hmax.eq_of_le (Ideal.comap_ne_top _ hQ.ne_top) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  show algebraMap ℤ (𝓞 K) (p : ℤ) ∈ Q
  simpa using h
private theorem ncard_places_dvd_eq_ncard_primesOver (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [← Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h)]
  congr 1
  ext Q
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.isPrime, liesOver_span_of_natCast_mem_flag_measures p hp v.asIdeal hv⟩
  · rintro ⟨hQ, hl⟩
    have hne : Q ≠ ⊥ := by
      rintro rfl
      have h1 := hl.over
      rw [Ideal.under_bot] at h1
      exact (by simpa [Ideal.span_singleton_eq_bot] using hpz.ne_zero : Ideal.span {(p : ℤ)} ≠ ⊥) h1
    refine ⟨⟨Q, hQ, hne⟩, ?_, rfl⟩
    have h2 : ((p : ℤ)) ∈ Q.under ℤ := hl.over ▸ Ideal.subset_span rfl
    simpa [Ideal.mem_comap] using h2
private theorem sum_ramificationIdx_mul_inertiaDeg_primesOver (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    haveI := span_natPrime_isMaximal p hp
    ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      Module.finrank ℚ K := by
  have := span_natPrime_isMaximal p hp
  rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
private theorem eq_one_of_pos_of_sum_eq_card {ι : Type} [Fintype ι] (f : ι → ℕ) (hpos : ∀ i, 0 < f i)
    (hs : ∑ i, f i = Fintype.card ι) (i : ι) : f i = 1 := by
  by_contra h
  have hlt : ∑ j, 1 < ∑ j, f j :=
    Finset.sum_lt_sum (fun j _ => hpos j) ⟨i, Finset.mem_univ _, by have := hpos i; omega⟩
  simp [hs] at hlt
private theorem ramificationIdx_inertiaDeg_eq_one_of_ncard_eq_finrank (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard = Module.finrank ℚ K)
    (Q : Ideal (𝓞 K)) [hQ : Q.IsPrime] (h : (p : 𝓞 K) ∈ Q) :
    Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := by
  have := span_natPrime_isMaximal p hp
  have := liesOver_span_of_natCast_mem_flag_measures p hp Q h
  have key := eq_one_of_pos_of_sum_eq_card (fun q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (fun q => by
      have := q.2.1
      exact Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _))
    (by rw [sum_ramificationIdx_mul_inertiaDeg_primesOver K p hp, ← hs, ncard_places_dvd_eq_ncard_primesOver K p hp, Set.ncard_eq_toFinset_card', Set.toFinset_card]) ⟨Q, hQ, inferInstance⟩
  exact mul_eq_one.mp key
private theorem natCast_not_mem_sq_of_ramificationIdx_eq_one (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∈ v.asIdeal) (he : v.asIdeal.ramificationIdx ℤ = 1) :
    (p : 𝓞 K) ∉ v.asIdeal ^ 2 := by
  intro h2
  have := liesOver_span_of_natCast_mem_flag_measures p hp v.asIdeal hv
  have hpne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (R := ℤ) (p := Ideal.span {(p : ℤ)}) (q := v.asIdeal) hpne] at he
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≤ v.asIdeal ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    simpa using h2
  unfold Ideal.ramificationIdx' at he
  by_cases hb : BddAbove {n | Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≤ v.asIdeal ^ n}
  · have h3 := le_csSup hb (show 2 ∈ {n | Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≤ v.asIdeal ^ n} from hmap)
    omega
  · rw [Nat.sSup_of_not_bddAbove hb] at he
    exact zero_ne_one he
private theorem val_lemma_7 (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∈ v.asIdeal) (hnot : (p : 𝓞 K) ∉ v.asIdeal ^ 2) :
    Valued.v ((p : ℕ) : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  have hc : ((p : ℕ) : v.adicCompletion K) = (((p : ℕ) : K) : v.adicCompletion K) := by
    first
      | exact (map_natCast (algebraMap K (v.adicCompletion K)) p).symm
      | norm_cast
      | rfl
  rw [hc, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ← map_natCast (algebraMap (𝓞 K) K) p,
    HeightOneSpectrum.valuation_of_algebraMap]
  have h0 : v.intValuation (p : 𝓞 K) ≠ 0 := v.intValuation_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h1 := (v.intValuation_le_pow_iff_mem (p : 𝓞 K) 1).mpr (by simpa using hv)
  have h2 : ¬ v.intValuation (p : 𝓞 K) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
    fun h => hnot ((v.intValuation_le_pow_iff_mem _ 2).mp h)
  rw [← WithZero.exp_log h0] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  push_cast at h1 h2
  omega
private theorem maximalIdeal_adicCompletionIntegers_eq_span_of_valued (K : Type) [Field K] [NumberField K] (p : ℕ) (v : HeightOneSpectrum (𝓞 K))
    (hval : Valued.v ((p : ℕ) : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {(p : v.adicCompletionIntegers K)} := by
  have hu : IsUnifV K v ((p : ℕ) : v.adicCompletion K) := hval
  have hne := Formalism.UG.P.tjcosets_ne_zero v _ hu
  have hpc : ((p : v.adicCompletionIntegers K) : v.adicCompletion K) = ((p : ℕ) : v.adicCompletion K) := by
    simp
  have hpm : (p : v.adicCompletionIntegers K) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    refine (Formalism.UG.P.tjcosets_mem_max v _).mpr ?_
    rw [hpc, hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  ext x
  constructor
  · intro hx
    have h0 : IsLocalRing.residue _ x = 0 := (IsLocalRing.residue_eq_zero_iff x).mpr hx
    have hm := (Formalism.UG.P.tjcosets_hmax v _ hu x).mpr h0
    refine Ideal.mem_span_singleton'.mpr ⟨⟨_, hm⟩, ?_⟩
    apply Subtype.ext
    show (((p : ℕ) : v.adicCompletion K)⁻¹ * (x : v.adicCompletion K)) *
      ((p : v.adicCompletionIntegers K) : v.adicCompletion K) = x
    rw [hpc]
    field_simp
  · intro hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mul_mem_left _ a hpm
end GlobalTheory.St.G.SplitPrime
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.St.G.SplitPrime
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (p : ℕ), p.Prime → SplitsIn E p → ({v : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ v.asIdeal}.ncard = Module.finrank ℚ F) ∧ ∀ (v : HeightOneSpectrum (𝓞 F)), (p : 𝓞 F) ∈ v.asIdeal → Nat.card (kv F v) = p ∧ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {(p : v.adicCompletionIntegers F)} ∧ ∃ sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F, (∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x)) ∧ ∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a) := by
  intro F E _ _ _ _ _ _ cm p hp hs
  have hσ : ∀ x, cm.sig (cm.sig x) = x := fun x => star_star x
  have hfix : ∀ x, cm.sig x = x → ∃ a, algebraMap F E a = x := fun x hx => (cm.fixed x).mp hx
  have hF := ncard_base (F := F) (E := E) p hp hs
  refine ⟨hF, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨-, hf⟩ := ramificationIdx_inertiaDeg_eq_one_of_ncard_eq_finrank F p hp hF v.asIdeal hv
    have := span_natPrime_isMaximal p hp
    have := v.isMaximal
    have hlo := liesOver_span_of_natCast_mem_flag_measures p hp v.asIdeal hv
    rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) v.asIdeal] at hf
    letI := Ideal.Quotient.field (Ideal.span {(p : ℤ)})
    have : Module.Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ v.asIdeal) := Module.finite_of_finrank_eq_succ hf
    let e := LinearEquiv.ofFinrankEq (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ v.asIdeal)
      (by rw [Module.finrank_self, hf])
    unfold kv
    rw [fm_card_residue v, ← Nat.card_congr e.toEquiv,
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  · obtain ⟨he, -⟩ := ramificationIdx_inertiaDeg_eq_one_of_ncard_eq_finrank F p hp hF v.asIdeal hv
    exact maximalIdeal_adicCompletionIntegers_eq_span_of_valued F p v (val_lemma_7 F p hp v hv (natCast_not_mem_sq_of_ramificationIdx_eq_one F p hp v hv he))
  · obtain ⟨w, w', hne⟩ := exists_two (F := F) (E := E) cm.deg2 p hp hs v hv
    obtain ⟨s⟩ := nonempty_splitCore cm.sig hσ hfix cm.deg2 v w w' hne
    exact ⟨s.φ, s.sig, s.alg⟩
end GlobalTheory.St.G.SplitPrime
