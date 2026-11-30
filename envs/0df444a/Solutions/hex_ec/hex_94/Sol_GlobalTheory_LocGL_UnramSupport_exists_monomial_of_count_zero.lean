-- Prove2me | solution 1 for GlobalTheory.LocGL.UnramSupport.exists_monomial_of_count_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:14:02.199385+00:00
-- url     : https://prove2.me/submissions/21d0265a-9a24-4241-8819-1141be1ed35b

import Mathlib
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_cc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClasses
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_b7.hex_ae.Thm_GlobalTheory_LocGL_SupportRing_pc_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_94.hex_0f.Thm_GlobalTheory_Published_RadfordShufflePolynomial_algebraicIndependent
import Theorems.hex_1b.hex_43.Thm_GlobalTheory_Published_radfordShufflePolynomial_holds
import Theorems.hex_1f.hex_76.Thm_GlobalTheory_ShuffleCount_coeff_eq_zero_of_aeval_eq_zero
import Theorems.hex_c6.hex_24.Thm_GlobalTheory_SmGL_Exponents_Realised_monomial
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.SupportRing.pc_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnramSupport
open MvPolynomial ValuativeRel
namespace GlobalTheory.LocGL.UnramSupport
theorem _root_.solution (I S : Type 1) (A : Type) [DecidableEq A] [LinearOrder A]
    (Ψ : (I →₀ ℤ) ≃+ MvPolynomial S ℤ) (M : I → List A → ℕ∞) (U : Set S) (ℓ : S → List A)
    (φ : S → GlobalTheory.ShuffleAlgebra ℚ A) (hinj : Set.InjOn ℓ U)
    (hU : ∀ Δ ∈ U, GlobalTheory.IsLyndon (ℓ Δ) ∧ φ Δ = GlobalTheory.ShuffleAlgebra.word ℚ (ℓ Δ))
    (h0 : ∀ Δ ∉ U, φ Δ = 0)
    (H : ∀ m : S →₀ ℕ, 0 ≤ Ψ.symm (MvPolynomial.monomial m 1) ∧ ∃ s : Multiset (List A),
      (∀ w, ((Ψ.symm (MvPolynomial.monomial m 1)).sum fun x a => (a.toNat : ℕ∞) * M x w) =
        (s.count w : ℕ∞)) ∧ (s.map (GlobalTheory.ShuffleAlgebra.word ℚ)).sum = m.prod fun Δ e => φ Δ ^ e)
    (y : I) (hy : ∀ w, M y w = 0) :
    ∃ m : S →₀ ℕ, (∃ Δ ∈ m.support, Δ ∉ U) ∧ Ψ.symm (MvPolynomial.monomial m 1) y ≠ 0 := by
  classical
  choose hpos s hs hsum using H
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hP⟩ : ∃ P, P = Ψ (Finsupp.single y 1) := ⟨_, rfl⟩
  have hPs : Ψ.symm P = Finsupp.single y 1 := by rw [hP, AddEquiv.symm_apply_apply]
  have hdec : Finsupp.single y (1 : ℤ) =
      ∑ m ∈ P.support, P.coeff m • Ψ.symm (MvPolynomial.monomial m 1) := by
    rw [← hPs]
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_zsmul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hcnt : ∀ (c : I →₀ ℤ) (t : Multiset (List A)), 0 ≤ c →
      (∀ w, (c.sum fun x a => (a.toNat : ℕ∞) * M x w) = (t.count w : ℕ∞)) → ∀ w,
      (t.count w : ℤ) = Finsupp.linearCombination ℤ (fun x => ((M x w).toNat : ℤ)) c := by
    intro c t hc ht w
    have hc' : ∀ x, 0 ≤ c x := fun x => by simpa using Finsupp.le_def.1 hc x
    have hfin : ∀ x ∈ c.support, M x w ≠ ⊤ := by
      intro x hx htop
      have hcx : c x ≠ 0 := Finsupp.mem_support_iff.1 hx
      have hn : ((c x).toNat : ℕ∞) ≠ 0 := by
        have := hc' x
        exact_mod_cast (by omega : (c x).toNat ≠ 0)
      have hle : ((c x).toNat : ℕ∞) * M x w ≤ c.sum fun x a => (a.toNat : ℕ∞) * M x w :=
        Finset.single_le_sum (f := fun x => ((c x).toNat : ℕ∞) * M x w) (fun _ _ => zero_le) hx
      rw [ht w, htop, ENat.mul_top hn] at hle
      exact ENat.natCast_ne_top _ (top_le_iff.1 hle)
    have h1 := ht w
    rw [Finsupp.sum] at h1
    have h2 : ∑ x ∈ c.support, ((c x).toNat : ℕ∞) * M x w =
        ((∑ x ∈ c.support, (c x).toNat * (M x w).toNat : ℕ) : ℕ∞) := by
      push_cast
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ENat.natCast_toNat (hfin x hx)]
    rw [h2, Nat.cast_inj] at h1
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← h1]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [smul_eq_mul, Int.toNat_of_nonneg (hc' x)]
  have hN : ∀ w, ∑ m ∈ P.support, P.coeff m * ((s m).count w : ℤ) = 0 := by
    intro w
    have e1 : ∀ m, ((s m).count w : ℤ) = Finsupp.linearCombination ℤ (fun x => ((M x w).toNat : ℤ))
        (Ψ.symm (MvPolynomial.monomial m 1)) := fun m => hcnt _ _ (hpos m) (hs m) w
    have e2 : ∑ m ∈ P.support, P.coeff m * ((s m).count w : ℤ) =
        Finsupp.linearCombination ℤ (fun x => ((M x w).toNat : ℤ))
          (∑ m ∈ P.support, P.coeff m • Ψ.symm (MvPolynomial.monomial m 1)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_zsmul, e1 m, smul_eq_mul]
    rw [e2, ← hdec, Finsupp.linearCombination_single, hy w]
    simp
  obtain ⟨Wset, hW⟩ : ∃ Wset : Finset (List A), ∀ m ∈ P.support, (s m).toFinset ⊆ Wset :=
    ⟨P.support.biUnion fun m => (s m).toFinset, fun m hm => Finset.subset_biUnion_of_mem (fun m => (s m).toFinset) hm⟩
  have hsum' : ∀ m ∈ P.support, (m.prod fun Δ e => φ Δ ^ e) =
      ∑ w ∈ Wset, ((s m).count w : ℚ) • GlobalTheory.ShuffleAlgebra.word ℚ w := by
    intro m hm
    rw [← hsum m, Finset.sum_multiset_map_count]
    simp_rw [Nat.cast_smul_eq_nsmul]
    refine Finset.sum_subset (hW m hm) fun w _ hw => ?_
    rw [Multiset.count_eq_zero.2 (by simpa using hw), zero_smul]
  have haeval : MvPolynomial.aeval φ (MvPolynomial.map (Int.castRingHom ℚ) P) = 0 := by
    have hterm : ∀ m ∈ P.support, algebraMap ℚ (GlobalTheory.ShuffleAlgebra ℚ A)
        ((Int.castRingHom ℚ) (P.coeff m)) * (m.prod fun Δ e => φ Δ ^ e) =
        ∑ w ∈ Wset, (((P.coeff m * ((s m).count w : ℤ) : ℤ) : ℚ)) • GlobalTheory.ShuffleAlgebra.word ℚ w := by
      intro m hm
      rw [hsum' m hm, ← Algebra.smul_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [smul_smul]
      congr 1
      push_cast
      simp
    conv_lhs => rw [P.as_sum]
    rw [map_sum, map_sum]
    simp only [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [← Finset.sum_smul]
    have h3 : (∑ m ∈ P.support, (((P.coeff m * ((s m).count w : ℤ)) : ℤ) : ℚ)) = 0 := by
      exact_mod_cast hN w
    rw [h3, zero_smul]
  have hind : AlgebraicIndependent ℚ (fun Δ : U => φ Δ) := by
    have h1 := (GlobalTheory.Published.RadfordShufflePolynomial.algebraicIndependent
      GlobalTheory.Published.radfordShufflePolynomial_holds ℚ A).comp
      (fun Δ : U => (⟨ℓ Δ, (hU Δ Δ.2).1⟩ : {w : List A // GlobalTheory.IsLyndon w}))
      (fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)))
    have hfun : (fun Δ : U => φ Δ) = (fun l : {w : List A // GlobalTheory.IsLyndon w} =>
        GlobalTheory.ShuffleAlgebra.word ℚ l.1) ∘ (fun Δ : U => (⟨ℓ Δ, (hU Δ Δ.2).1⟩ : {w : List A // GlobalTheory.IsLyndon w})) :=
      funext fun Δ => (hU Δ Δ.2).2
    rw [hfun]
    exact h1
  have hcoef : ∀ m : S →₀ ℕ, (∀ Δ ∈ m.support, Δ ∈ U) → P.coeff m = 0 := by
    intro m hm
    have := GlobalTheory.ShuffleCount.coeff_eq_zero_of_aeval_eq_zero U φ hind h0 _ haeval m hm
    rw [MvPolynomial.coeff_map] at this
    simpa using this
  have h1 := congrArg (fun f => f y) hdec
  simp only [Finsupp.single_eq_same, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul] at h1
  rw [Finset.sum_eq_zero] at h1
  · exact one_ne_zero h1
  · intro m _
    by_cases hm : ∃ Δ ∈ m.support, Δ ∉ U
    · rw [hcon m hm, mul_zero]
    · push Not at hm
      rw [hcoef m hm, zero_mul]
end GlobalTheory.LocGL.UnramSupport
