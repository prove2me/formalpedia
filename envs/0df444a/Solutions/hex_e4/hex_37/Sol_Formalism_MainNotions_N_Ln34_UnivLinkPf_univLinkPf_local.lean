-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:35:06.469147+00:00
-- url     : https://prove2.me/submissions/88ffe2b7-554b-4244-906e-22ff5381f13b

import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_d9.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfB
import Theorems.hex_c3.hex_88.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_cong
import Theorems.hex_a6.hex_12.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_class
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e9.hex_8b.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_InvL_le
import Theorems.hex_3b.hex_57.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_InvS_anti
import Theorems.hex_36.hex_59.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_LamLA_le
import Theorems.hex_35.hex_c9.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_basis
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.UnivLinkPf
theorem _root_.solution [StrongRankCondition O] {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ) (hK : W.ClKNat)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M σ κ y₁ S η m : ℕ}
    {c : ZMod n} {up : (K →ₐ[Qp] LL) → Bool} {b : (K →ₐ[Qp] LL) → ℕ}
    {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
    (hβα : ∀ y hy x hx, β T₂ ⟨y, hy⟩ = mkLA W T₂ π' Eπ h' M c x hx →
      α T₂ ⟨x, hx⟩ = mkP W T₂ π' Eπ h' M c (((PD.p : ℕ) : O) ^ (2 * σ) • y)
        ((LamPS W T₂ Eπ h' c).smul_mem _ hy))
    (hMF : ModelF W T₂ Pt π' Eπ h' M c α β) (hM : 1 ≤ M)
    (hR₁ : InvLift W T₁ π' Eπ h' M σ c) (hR₂ : InvLift W T₂ π' Eπ h' M σ c)
    (hC₁ : ClassMap W T₁ π' Eπ h' M c) (hC₂ : ClassMap W T₂ π' Eπ h' M c)
    (hk : KapPi W c S h' κ up b)
    (hU1 : FirstPropositionFrame W F Pt π' Eπ h' M c S η m up b β) (hL : HypL (PD := PD) F S η m h' up b)
    (hU2 : SecondPropositionFree W T₂ Pt π' Eπ h' c)
    (hU3 : ThirdPropositionSlot W F Pt π' Eπ h' M S up b c y₁ α) :
    ∃ s₀ : Finset (G → T₂.V), s₀.card ≤ finrank K₀ K * (finrank K₀ K + 1) * m ∧
      (s₀ : Set (G → T₂.V)) ⊆ latticeFiniteCocycles PD T₂.L ∧
      ∀ x ∈ JZ W T₂ π' Eπ h' M c, ((PD.p : ℕ) : O) ^ (σ + (2 * σ + κ + y₁)) • x ∈
        F.ImF PD ⊔ Submodule.span O (s₀ : Set (G → T₂.V)) := by
  classical
  obtain ⟨u, hu⟩ := hk
  obtain ⟨Lr, k, ell, hell, hrk, hFil, -, hU1w⟩ := hU1 hL
  obtain ⟨hfin, hfree, hrk2⟩ := hU2 Lr
  have := hfin
  have := hfree
  obtain ⟨xb, hxb⟩ := univLinkPf_basis W T₂ Pt π' Eπ h' c Lr
  have hxbL : ∀ i, (xb i : LA W T₂ π' c) ∈ LamLA W T₂ π' Eπ h' c ⊤ := fun i =>
    univLinkPf_LamLA_le W T₂ π' Eπ h' c Lr (Submodule.mem_inf.1 (xb i).2).1
  choose Yb hYb using fun i => Submodule.Quotient.mk_surjective _ (α T₂ ⟨xb i, hxbL i⟩)
  have hYbI : ∀ i, (Yb i : W.DD T₂) ∈ InvS W T₂ π' Eπ h' 1 c := fun i =>
    hMF.2.2.2.1 _ (hxbL i) _ (Yb i).2 (hYb i).symm
      (univLinkPf_InvL_le W T₂ Pt π' Eπ h' c Lr (xb i).2)
  choose Ybb hYbb hYbbR using fun i => hR₂.1 _ (hYbI i)
  choose zb hzb hzbZ using fun i => hC₂.1 _ (hYbb i)
  let Pb : Fin (finrank O (IIrest W T₂ Pt π' Eπ h' c Lr)) → ↥(W.wachCocyclesDelta T₂) :=
    fun i => ⟨(Ybb i, zb i), hzbZ i⟩
  choose κb hκbf hκbZ hκbcl using fun i => hC₂.2.2 (Pb i) (hYbb i) (hzb i)
  refine ⟨Finset.univ.image κb, ?_, ?_, ?_⟩
  · calc (Finset.univ.image κb).card ≤ Finset.univ.card := Finset.card_image_le
      _ = finrank O (IIrest W T₂ Pt π' Eπ h' c Lr) := by simp
      _ ≤ (finrank K₀ K + 1) * finrank O Lr := hrk2
      _ ≤ (finrank K₀ K + 1) * (finrank K₀ K * m) := Nat.mul_le_mul_left _ hrk
      _ = finrank K₀ K * (finrank K₀ K + 1) * m := by ring
  · intro κ' hκ'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hκ')
    exact hκbf i
  · intro x hx
    unfold JZ at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hκ, w, hwM, z, hzM, hwz, hcl⟩ := hy
      have hw1 := univLinkPf_InvS_anti W T₂ π' Eπ h' c hM hwM
      obtain ⟨w₁, hw₁, o, hrel⟩ := univLinkPf_cong W F hβα hMF hM u hu hU3 Lr ell hell hFil xb hxb
        hxbL Yb (fun i => (hYb i).symm) w hw1 (hU1w w hw1)
      obtain ⟨pr₁, hp1, hp2, heq⟩ := univLinkPf_class W F hc₁ hc₂ hK hR₁ hR₂ hC₁ hC₂
        (fun i => (Yb i : W.DD T₂)) Ybb hYbb hYbbR Pb (fun i => rfl) hzb ⟨(w, z), hwz⟩ hwM hzM
        w₁ hw₁ o hrel
      obtain ⟨κ₁, hκ₁f, hκ₁Z, hκ₁cl⟩ := hC₁.2.2 pr₁ hp1 hp2
      have hZ : ((PD.p : ℕ) : O) ^ (σ + (2 * σ + κ + y₁)) • (⟨y, hκ⟩ : ↥(latticeCocycles T₂.L)) -
          ⟨F.post κ₁, F.post_Z1T κ₁ hκ₁Z⟩ - ∑ i, o i • (⟨κb i, hκbZ i⟩ : ↥(latticeCocycles T₂.L)) ∈
          (latticeCoboundaries T₂.L).comap (latticeCocycles T₂.L).subtype := by
        have h1 : Submodule.mkQ ((latticeCoboundaries T₂.L).comap (latticeCocycles T₂.L).subtype) (⟨y, hκ⟩ : ↥(latticeCocycles T₂.L)) =
            W.clK T₂ ⟨(w, z), hwz⟩ := hcl
        have h2 : Submodule.mkQ ((latticeCoboundaries T₂.L).comap (latticeCocycles T₂.L).subtype)
            (⟨F.post κ₁, F.post_Z1T κ₁ hκ₁Z⟩ : ↥(latticeCocycles T₂.L)) = LatHom.H1map F (W.clK T₁ pr₁) := by
          rw [← hκ₁cl]; rfl
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
        simp only [map_sub, map_sum, map_smul]
        rw [h1, h2, sub_sub, sub_eq_zero]
        exact heq.trans (congrArg (LatHom.H1map F (W.clK T₁ pr₁) + ·)
          (Finset.sum_congr rfl fun i _ => congrArg (o i • ·) (hκbcl i).symm))
      have hB := Submodule.mem_comap.1 hZ
      simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul,
        Submodule.coe_sum, Submodule.coe_mk] at hB
      have hImF : F.post κ₁ ∈ F.ImF PD := by
        unfold LatHom.ImF; exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hκ₁f)
      have hBI : ((PD.p : ℕ) : O) ^ (σ + (2 * σ + κ + y₁)) • y - F.post κ₁ -
          ∑ i, o i • κb i ∈ F.ImF PD := by
        unfold LatHom.ImF; exact Submodule.mem_sup_right hB
      have hsp : ∑ i, o i • κb i ∈ Submodule.span O (↑(Finset.univ.image κb) : Set (G → T₂.V)) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hall := Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem _ hImF hBI) :
          _ ∈ F.ImF PD ⊔ Submodule.span O (↑(Finset.univ.image κb) : Set (G → T₂.V)))
        (Submodule.mem_sup_right hsp :
          _ ∈ F.ImF PD ⊔ Submodule.span O (↑(Finset.univ.image κb) : Set (G → T₂.V)))
      convert hall using 1
      abel
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ a hy
end Formalism.MainNotions.N.Ln34.UnivLinkPf
