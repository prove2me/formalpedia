-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_T_Desc_SLF_sliceVan_of_frob__4860c53a3dc6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:37.653449+00:00
-- url     : https://prove2.me/submissions/edd11971-23b5-419f-a60d-db68b38ea86a

import Definitions.hex_24.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Pieces
import Definitions.hex_e8.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_SliceVanOfFrob
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_07.hex_c4.Thm_GroundTheory_Automorphic_Whittaker_GoodPiece_smul
import Theorems.hex_53.hex_95.Thm_GroundTheory_Automorphic_Whittaker_exists_isCompact_isOpen_between
import Theorems.hex_43.hex_68.Thm_GroundTheory_Automorphic_Whittaker_isCompact_support
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
import Theorems.hex_0b.hex_30.Thm_PositivityTheory_PfBern_Loc_pullL_pullL_symm
import Theorems.hex_27.hex_56.Thm_PositivityTheory_PfBern_Loc_restr_surjective
import Theorems.hex_42.hex_52.Thm_PositivityTheory_RgUd_T_Desc_Asm_aeval_conj
import Theorems.hex_76.hex_49.Thm_PositivityTheory_RgUd_T_Desc_Asm_comm_aeval
import Theorems.hex_6e.hex_64.Thm_PositivityTheory_RgUd_T_Desc_SLF_CRAdj_cr_adj
import Theorems.hex_47.hex_c4.Thm_PositivityTheory_RgUd_T_Desc_SLF_P_mem_Tset
import Theorems.hex_4e.hex_94.Thm_PositivityTheory_RgUd_T_Desc_SLF_continuousSMul_actT
import Theorems.hex_f5.hex_60.Thm_PositivityTheory_RgUd_T_Desc_SLF_continuousSMul_actX
import Theorems.hex_ba.hex_18.Thm_PositivityTheory_RgUd_T_Desc_SLF_continuous_act
import Theorems.hex_6f.hex_63.Thm_PositivityTheory_RgUd_T_Desc_SLF_continuous_aevalM
import Theorems.hex_e6.hex_ee.Thm_PositivityTheory_RgUd_T_Desc_SLF_exists_conj_eq_semisimple
import Theorems.hex_36.hex_3f.Thm_PositivityTheory_RgUd_T_Desc_SLF_exists_distr_on
import Theorems.hex_7c.hex_c0.Thm_PositivityTheory_RgUd_T_Desc_SLF_exists_functional
import Theorems.hex_8b.hex_d7.Thm_PositivityTheory_RgUd_T_Desc_SLF_exists_quotient_homeo
import Theorems.hex_26.hex_c9.Thm_PositivityTheory_RgUd_T_Desc_SLF_isClosed_Tset
import Theorems.hex_00.hex_5d.Thm_PositivityTheory_RgUd_T_Desc_SLF_isPretransitive_actT
import Theorems.hex_7a.hex_cc.Thm_PositivityTheory_RgUd_T_Desc_SLF_isUnimod_of_equiv
import Theorems.hex_7b.hex_ff.Thm_PositivityTheory_RgUd_T_Desc_SLF_mem_Bz_adj
import Theorems.hex_4c.hex_8a.Thm_PositivityTheory_RgUd_T_Desc_SLF_mem_Gz_adj_iff
import Theorems.hex_08.hex_90.Thm_PositivityTheory_RgUd_T_Desc_SLF_sck
import Theorems.hex_32.hex_cb.Thm_PositivityTheory_RgUd_T_Desc_SLF_tdk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker MeasureTheory
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLF
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
open PositivityTheory.PfBern.Loc (SC restr restr_surjective pullL mulInd)
open PositivityTheory.PfBern.Frob (FrobeniusReciprocity IsUnimod eqv eqvF transl translF Fib fibSmul)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000
namespace PositivityTheory.RgUd.T.Desc.SLF
theorem _root_.solution [CharZero k] (hFr : FrobeniusReciprocity) (hU : Unimod (k := k)) : SliceVan (k := k) := by
  intro n Z hZ s hs hss hV F P hFc hFB hFinv hP ξ hsupp hinv f hf
  have hCR : CR (adj Z s) := CRAdj.cr_adj Z hZ s hs hss
  haveI : T2Space k := t2k
  haveI : TotallyDisconnectedSpace k := tdk
  haveI : SecondCountableTopology k := sck
  haveI : TotallyDisconnectedSpace (Matrix (Fin n) (Fin n) k) := inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → k))
  rcases F.eq_empty_or_nonempty with hF0 | ⟨x0, hx0⟩
  · exact hsupp f ⟨hf.1, Set.subset_univ _⟩ (fun p hp => by simp [hF0] at hp)
  have hsT : s ∈ Tset F P := by
    obtain ⟨g, hg, e⟩ := exists_conj_eq_semisimple hP (P_mem_Tset hP hx0)
    rw [← e]
    exact cj_mem_Tset hFinv hg (P_mem_Tset hP hx0)

  letI A := actT (P := P) hFinv
  haveI := continuousSMul_actT (P := P) hFinv
  haveI := isPretransitive_actT hFinv hP hsT
  haveI : LocallyCompactSpace (Tset F P) := (isClosed_Tset hFc P).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let t : Tset F P := ⟨s, hsT⟩
  obtain ⟨e, he⟩ := exists_quotient_homeo (G := GzS Z) t
  let H := MulAction.stabilizer (GzS Z) t
  have hHc : IsClosed (H : Set (GzS Z)) := by
    have : (H : Set (GzS Z)) = (fun g : GzS Z => g • t) ⁻¹' {t} := by ext g; rfl
    rw [this]
    exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
  haveI : LocallyCompactSpace H := hHc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have memH : ∀ g : GzS Z, g ∈ H ↔ s * g.1.val = g.1.val * s := by
    intro g
    have h1 : g.1⁻¹.val * g.1.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 : g.1.val * g.1⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    show g • t = t ↔ _
    constructor
    · intro h
      have e1 : g.1.val * s * g.1⁻¹.val = s := congrArg Subtype.val h
      calc s * g.1.val = g.1.val * s * g.1⁻¹.val * g.1.val := by rw [e1]
        _ = g.1.val * s := by rw [mul_assoc, h1, mul_one]
    · intro h
      apply Subtype.ext
      change g.1.val * s * g.1⁻¹.val = s
      rw [← h, mul_assoc, h2, mul_one]
  have uG : IsUnimod (GzS Z) := hU n Z hZ
  let φ : H ≃ₜ* GzS (adj Z s) :=
    { toFun := fun h => ⟨h.1.1, mem_Gz_adj_iff.2 ⟨h.1.2, (memH h.1).1 h.2⟩⟩
      invFun := fun g => ⟨⟨g.1, (mem_Gz_adj_iff.1 g.2).1⟩, (memH _).2 (mem_Gz_adj_iff.1 g.2).2⟩
      left_inv := fun h => rfl
      right_inv := fun g => rfl
      map_mul' := fun a b => rfl
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  have uH : IsUnimod H := isUnimod_of_equiv φ (hU n (adj Z s) hCR)

  letI B := actX (F := F) hFinv
  haveI := continuousSMul_actX (F := F) hFinv
  have hXc : IsClosed (Xs F) := hFc.prod isClosed_univ
  haveI : LocallyCompactSpace (Xs F) := hXc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let σX : Xs F → Tset F P := fun q => ⟨aeval q.1.1 P, P_mem_Tset hP q.2.1⟩
  have hσc : Continuous σX :=
    Continuous.subtype_mk ((continuous_aevalM P).comp (continuous_fst.comp continuous_subtype_val)) _
  have hσeq : ∀ (g : GzS Z) (q : Xs F), σX (g • q) = g • σX q := fun g q =>
    Subtype.ext (Asm.aeval_conj g.1 q.1.1 P)
  have he_eq : ∀ (g : GzS Z) (c : GzS Z ⧸ H), e (g • c) = g • e c := by
    intro g c
    induction c using QuotientGroup.induction_on with
    | H g' => rw [MulAction.Quotient.smul_mk, he, he, smul_assoc]
  let p : Xs F → GzS Z ⧸ H := fun q => e.symm (σX q)
  have hpc : Continuous p := e.symm.continuous.comp hσc
  have hp : ∀ (g : GzS Z) (q : Xs F), p (g • q) = g • p q := by
    intro g q
    apply e.injective
    simp only [p, Homeomorph.apply_symm_apply, he_eq, hσeq]
  have hfib : ∀ q : Xs F, p q = ((1 : GzS Z) : GzS Z ⧸ H) ↔ aeval q.1.1 P = s := by
    intro q
    constructor
    · intro h
      have h' : σX q = e ((1 : GzS Z) : GzS Z ⧸ H) := by rw [← h]; simp [p]
      rw [he, one_smul] at h'
      exact congrArg Subtype.val h'
    · intro h
      apply e.injective
      simp only [p, Homeomorph.apply_symm_apply, he, one_smul]
      exact Subtype.ext h

  letI : MeasurableSpace (GzS Z) := borel _
  haveI : BorelSpace (GzS Z) := ⟨rfl⟩
  obtain ⟨Fr, hFr1, -⟩ := hFr (GzS Z) H hHc uG uH (Xs F) p hpc hp (1 : GzS Z →* ℂˣ)
    (by simpa using continuous_const) Measure.haar Measure.haar

  obtain ⟨D, hD⟩ := exists_distr_on ξ hXc hsupp
  let actH : GL (Fin n) k → Sp k n ≃ₜ Sp k n := fun g =>
    { toFun := act g, invFun := act g⁻¹
      left_inv := fun q => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun q => by rw [← act_mul, mul_inv_cancel, act_one]
      continuous_toFun := continuous_act.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := continuous_act.comp (continuous_const.prodMk continuous_id) }
  have hDeqv : D ∈ eqv (Xs F) (1 : GzS Z →* ℂˣ) := by
    intro g φ0
    obtain ⟨f0, rfl⟩ := restr_surjective hXc φ0
    let f1 : SC (Sp k n) := pullL (actH g⁻¹.1) f0
    have e1 : transl g (restr hXc f0) = restr hXc f1 := Subtype.ext (funext fun x => rfl)
    rw [e1]
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
    exact ((hD f1).symm.trans (hinv g⁻¹.1 (g⁻¹).2 f0 ⟨f0.2, Set.subset_univ _⟩)).trans (hD f0)
  let C : Set (Xs F) := {q | q.1.2 = 0}
  have hCc : IsClosed C := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hCinv : ∀ (g : GzS Z), ∀ x ∈ C, g • x ∈ C := by
    intro g x hx
    change g.1.val *ᵥ x.1.2 = 0
    rw [show x.1.2 = 0 from hx, Matrix.mulVec_zero]
  have hSD : PositivityTheory.PfBern.Frob.SupportedIn (D : PositivityTheory.PfBern.Frob.Distr (Xs F)) C := by
    refine (hFr1 ⟨D, hDeqv⟩ C hCc hCinv).2 ?_
    intro φ0 hφ0
    have hEeqv := (Fr ⟨D, hDeqv⟩).2
    set E : PositivityTheory.PfBern.Frob.Distr (Fib p) := ((Fr ⟨D, hDeqv⟩ : eqvF hp _) : PositivityTheory.PfBern.Frob.Distr (Fib p)) with hEdef
    let Ys : Set (Sp k n) := {q | q.1 ∈ F ∧ aeval q.1 P = s}
    have hYc : IsClosed Ys := (hFc.preimage continuous_fst).inter
      (isClosed_eq ((continuous_aevalM P).comp continuous_fst) continuous_const)
    let hY : Fib p ≃ₜ Ys :=
      { toFun := fun z => ⟨z.1.1, z.1.2.1, (hfib z.1).1 z.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1, trivial⟩, (hfib _).2 y.2.2⟩
        left_inv := fun z => rfl
        right_inv := fun y => rfl
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
    let E' : PositivityTheory.PfBern.Loc.Distr Ys := E.comp (pullL hY)
    obtain ⟨η, hη⟩ := exists_functional hYc E'
    have hcommY : ∀ y ∈ Ys, s * y.1 = y.1 * s := by
      intro y hy
      have := Asm.comm_aeval (a := y.1) (x := y.1) rfl P
      rw [hy.2] at this
      exact this.symm
    have hSη : Supp η (Bz (adj Z s) ×ˢ Set.univ) := by
      intro f hf1 hvan
      have hr : restr hYc ⟨f, hf1.1⟩ = 0 := Subtype.ext (funext fun y =>
        hvan y.1 ⟨mem_Bz_adj (hFB y.2.1) (hcommY y.1 y.2), trivial⟩)
      have := hη ⟨f, hf1.1⟩
      rw [hr, map_zero] at this
      exact this
    have hIη : Inv (adj Z s) η := by
      intro h hh f hf1
      obtain ⟨hhZ, hhs⟩ := mem_Gz_adj_iff.1 hh
      let hG : GzS Z := ⟨h, hhZ⟩
      let hH : H := ⟨hG, (memH hG).2 hhs⟩
      let f1 : SC (Sp k n) := pullL (actH h) ⟨f, hf1.1⟩
      have key : pullL hY (restr hYc f1) = translF hp hH⁻¹ (pullL hY (restr hYc ⟨f, hf1.1⟩)) :=
        Subtype.ext (funext fun z => rfl)
      have h1 : η (fun q => f (act h q)) = η f1 := rfl
      rw [h1, hη f1, hη ⟨f, hf1.1⟩]
      change E (pullL hY (restr hYc f1)) = E (pullL hY (restr hYc ⟨f, hf1.1⟩))
      rw [key]
      exact (hEeqv hH⁻¹ _).trans (by simp)
    have hkill := hV η hSη hIη
    let φ' : SC Ys := pullL hY.symm φ0
    obtain ⟨f0, hf0⟩ := restr_surjective hYc φ'
    have hsupp' : Function.support (φ' : Ys → ℂ) ⊆ {y | y.1.2 ≠ 0} := fun y hy => hφ0 hy
    have hK : IsCompact (Subtype.val '' Function.support (φ' : Ys → ℂ)) :=
      (isCompact_support φ'.2).image continuous_subtype_val
    have hKsub : Subtype.val '' Function.support (φ' : Ys → ℂ) ⊆ {q : Sp k n | q.2 ≠ 0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hsupp' hy
    have hUo : IsOpen {q : Sp k n | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    obtain ⟨Bc, hBc, hBo, hKB, hBU⟩ := exists_isCompact_isOpen_between hK hUo hKsub
    let f : SC (Sp k n) := mulInd Bc ⟨hBc.isClosed, hBo⟩ f0
    have hrf : restr hYc f = φ' := by
      apply Subtype.ext
      funext y
      change Bc.indicator 1 y.1 * (f0 : Sp k n → ℂ) y.1 = (φ' : Ys → ℂ) y
      have e0 : (f0 : Sp k n → ℂ) y.1 = (φ' : Ys → ℂ) y := congrFun (congrArg Subtype.val hf0) y
      by_cases hyB : y.1 ∈ Bc
      · simp [hyB, e0]
      · have : (φ' : Ys → ℂ) y = 0 := by
          by_contra hne
          exact hyB (hKB ⟨y, hne, rfl⟩)
        simp [hyB, this]
    have hfU : (f : Sp k n → ℂ) ∈ supportedIn {q : Sp k n | q.2 ≠ 0} := by
      refine ⟨f.2, fun q hq => hBU ?_⟩
      by_contra hqB
      exact hq (by simp [f, mulInd, hqB])
    have hz := hkill f hfU
    rw [hη f, hrf] at hz
    have e2 : pullL hY φ' = φ0 := PositivityTheory.PfBern.Loc.pullL_pullL_symm hY φ0
    change E (pullL hY φ') = 0 at hz
    rw [e2] at hz
    exact hz

  rw [show ξ f = D (restr hXc ⟨f, hf.1⟩) from hD ⟨f, hf.1⟩]
  refine hSD _ fun x hx hxC => hx ?_
  have h0 : x.1.2 = 0 := hxC
  show f x.1 = 0
  by_contra hfx
  exact hf.2 hfx h0
end PositivityTheory.RgUd.T.Desc.SLF
