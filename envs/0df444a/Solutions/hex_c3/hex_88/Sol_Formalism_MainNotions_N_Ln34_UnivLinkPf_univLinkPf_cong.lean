-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:23:02.536155+00:00
-- url     : https://prove2.me/submissions/859106bc-08f5-4793-a5f5-a697d62326a1

import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_d9.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfB
import Theorems.hex_4c.hex_3b.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_osmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9a.hex_8a.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_transport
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
theorem _root_.solution {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M σ κ y₁ S : ℕ} {c : ZMod n}
    {up : (K →ₐ[Qp] LL) → Bool} {b : (K →ₐ[Qp] LL) → ℕ}
    {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
    (hβα : ∀ y hy x hx, β T₂ ⟨y, hy⟩ = mkLA W T₂ π' Eπ h' M c x hx →
      α T₂ ⟨x, hx⟩ = mkP W T₂ π' Eπ h' M c (((PD.p : ℕ) : O) ^ (2 * σ) • y)
        ((LamPS W T₂ Eπ h' c).smul_mem _ hy))
    (hMF : ModelF W T₂ Pt π' Eπ h' M c α β) (hM : 1 ≤ M)
    (u : O) (hu : u * piOm1 W c S h' up b = ((PD.p : ℕ) : O) ^ κ)
    (hU3 : ThirdPropositionSlot W F Pt π' Eπ h' M S up b c y₁ α)
    (Lr : Submodule O (LcQ W T₂ π' c)) {k : ℕ} (ell : Fin k → W.DD T₂)
    (hell : ∀ j, ell j ∈ NcS W T₂ (c - 1))
    (hFil : ∀ j τ, Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c → up τ = true → ell j ∈ FilL W T₂ Pt c τ (b τ))
    {r : ℕ} (xb : Fin r → ↥(InvL W T₂ Pt π' Eπ h' c Lr))
    (hxb : ∀ x : ↥(InvL W T₂ Pt π' Eπ h' c Lr), ∃ o : Fin r → O,
      (x : LA W T₂ π' c) - ∑ i, o i • (xb i : LA W T₂ π' c) ∈ piNL W T₂ Pt π' Eπ h' c 1)
    (hxbL : ∀ i, (xb i : LA W T₂ π' c) ∈ LamLA W T₂ π' Eπ h' c ⊤)
    (Yb : Fin r → ↥(LamPS W T₂ Eπ h' c))
    (hYb : ∀ i, α T₂ ⟨xb i, hxbL i⟩ = Submodule.Quotient.mk (Yb i))
    (w : W.DD T₂) (hw : w ∈ InvS W T₂ π' Eπ h' 1 c)
    (hU1w : ∃ (f : Fin k → W.EE) (x : LA W T₂ π' c)
      (hx : x ∈ LamLA W T₂ π' Eπ h' c ⊤) (xr : LA W T₂ π' c),
      (∀ j, IsCoord W Pt π' Eπ h' S up b c (f j)) ∧
      (∀ j, f j ⊗ₜ mkL W T₂ π' c (ell j) (hell j) ∈ InvL W T₂ Pt π' Eπ h' c ⊤) ∧
      xr ∈ InvL W T₂ Pt π' Eπ h' c Lr ∧
      β T₂ ⟨piOm1 W c S h' up b • w, (LamPS W T₂ Eπ h' c).smul_mem _ (Submodule.mem_inf.mp hw).1⟩ =
        mkLA W T₂ π' Eπ h' M c x hx ∧
      x - ∑ j, f j ⊗ₜ mkL W T₂ π' c (ell j) (hell j) - xr ∈ piNL W T₂ Pt π' Eπ h' c 1) :
    ∃ w₁ ∈ InvS W T₁ π' Eπ h' 1 c, ∃ o : Fin r → O,
      ((PD.p : ℕ) : O) ^ (2 * σ + κ + y₁) • w - W.map F w₁ - ∑ i, o i • (Yb i : W.DD T₂) ∈
        PiNS W T₂ π' 1 := by
  obtain ⟨f, x, hx, xr, hcoord, hfl, hxr, hβ, hrel⟩ := hU1w
  have hαx := hβα _ _ x hx hβ
  obtain ⟨o, ho⟩ := hxb ⟨xr, hxr⟩
  let Xj : Fin k → ↥(LamLA W T₂ π' Eπ h' c ⊤) := fun j =>
    ⟨f j ⊗ₜ mkL W T₂ π' c (ell j) (hell j), (Submodule.mem_inf.1 (hfl j)).1⟩
  choose Yj hYj using fun j => Submodule.Quotient.mk_surjective _ (α T₂ (Xj j))
  have hrel' : x - ∑ j, (Xj j : LA W T₂ π' c) -
      ∑ i, o i • ((⟨xb i, hxbL i⟩ : ↥(LamLA W T₂ π' Eπ h' c ⊤)) : LA W T₂ π' c) ∈
      piNL W T₂ Pt π' Eπ h' c 1 := by
    have h := Submodule.add_mem _ hrel ho
    rw [sub_add_sub_cancel] at h
    exact h
  have htr := univLinkPf_transport W T₂ hMF hM ⟨x, hx⟩ _ hαx Xj Yj (fun j => (hYj j).symm)
    (fun i => ⟨xb i, hxbL i⟩) Yb hYb o hrel'
  have hL : ∀ j, LiftsBy W F π' Eπ h' y₁ c (Yj j : W.DD T₂) := fun j =>
    hU3 (f j) (hcoord j) (ell j) (hell j) (hFil j) (Xj j).2 (Yj j) (Yj j).2 (hYj j).symm
  choose w₁ hw₁ hw₁r using fun j => (hL j).2
  refine ⟨∑ j, u • w₁ j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ u (hw₁ j),
    fun i => ((PD.p : ℕ) : O) ^ y₁ * u * o i, ?_⟩
  have htr' := (Submodule.Quotient.mk_eq_zero (PiNS W T₂ π' 1)).2 htr
  rw [← Submodule.mkQ_apply] at htr'
  simp only [map_sub, map_sum, map_smul] at htr'
  rw [sub_sub, sub_eq_zero] at htr'
  have hq2 : ∀ j, (PiNS W T₂ π' 1).mkQ (W.map F (w₁ j)) =
      ((PD.p : ℕ) : O) ^ y₁ • (PiNS W T₂ π' 1).mkQ (Yj j : W.DD T₂) := by
    intro j
    have h := (Submodule.Quotient.mk_eq_zero (PiNS W T₂ π' 1)).2 (hw₁r j)
    rw [← Submodule.mkQ_apply, map_sub, map_smul, sub_eq_zero] at h
    exact h.symm
  have hc : ((PD.p : ℕ) : O) ^ (2 * σ + κ + y₁) =
      (((PD.p : ℕ) : O) ^ y₁ * u) * (((PD.p : ℕ) : O) ^ (2 * σ) * piOm1 W c S h' up b) := by
    rw [pow_add, pow_add, ← hu]; ring
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  simp only [map_sub, map_sum, map_smul, univLinkPf_map_osmul, hq2]
  rw [hc, mul_smul (((PD.p : ℕ) : O) ^ y₁ * u),
    mul_smul (((PD.p : ℕ) : O) ^ (2 * σ)) (piOm1 W c S h' up b), htr', smul_add,
    Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]
  rw [mul_comm u (((PD.p : ℕ) : O) ^ y₁)]
  abel
end Formalism.MainNotions.N.Ln34.UnivLinkPf
