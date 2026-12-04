-- Prove2me | solution 1 for GlobalTheory.OnTies.exists_onTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:05.224037+00:00
-- url     : https://prove2.me/submissions/2d85302f-fe7c-4186-bc64-b4421c056660

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Theorems.hex_61.hex_89.Thm_GlobalTheory_OnTies_toForms_bijective
import Theorems.hex_44.hex_76.Thm_GlobalTheory_OnTies_charInt_coe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4b.hex_b6.Thm_GlobalTheory_FormTies_exists_formTieK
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open GlobalTheory.FormTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : Full D} [inst : Algebra T.J.Q.c.F D.what₂.LL] {R : RealDat D A T.J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.OnTies
theorem _root_.solution (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D)
    {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    (O : OnObj S P oc) (ι : Bs.J → Fin D.R.m) (p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ)
    (wL wF : ∀ i, WeightFamilies.Wt D ((ι i : ℕ) + 1)) (nT : ℕ) (inc : P →* G)
    (ℓ : ∀ i, G → (LaMod (T.Q.Dw ((ι i : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι i : ℕ) + 1)) T.Q.l))
    (ρ : ∀ i, Representation (recB h.toLawsCore).KO P ((recB h.toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i))))
    (hρ : ∀ i, IsLevAct T.toTop h ((ι i : ℕ) + 1) (κ (ι i)) (fun g => ℓ i (inc g)) fun g F => ρ i g F)
    (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) (ph : Bs.J → ℂ) :
    ∃ (O' : OnObj S P oc) (z : ∀ i, (Fin (O'.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
        D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i)))
      (y : ∀ v i, (Fin (O'.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A (ι i) (R.mu v) U ψ) → D.what₂.LL)),
      O'.pde = O.pde ∧ ∀ v i, OnTie h fw hinj EX (p v) (ι i) (wL i) (wF i) nT O' v i (z i) (fun g F => ρ i g F) inc (ℓ i) U ψ
        (ph i) (y v i) := by
  classical
  obtain ⟨O₁, z, -, hp, -, H⟩ := exists_formTieK (B := recB h.toLawsCore) (P6 := T.G.P) hinj EX O (fun i => (ι i : ℕ) + 1)
    (fun _ i => recPJ h ((ι i : ℕ) + 1) (inR_succ (ι i))) p (fun i => κ (ι i)) wL wF nT ρ
  let w : ∀ i, (Fin (O₁.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (R.nW (ι i)) → D.what₂.LL) := fun i =>
    LinearEquiv.ofBijective (toForms h fw (ι i) (z i)) (toForms_bijective h fw (ι i) (z i))
  let e : ∀ i, (Fin (O₁.nZ i) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (O₁.nZ i) → D.what₂.LL) := fun i =>
    (w i).symm.toLinearMap ∘ₗ (R.FW (ι i)).eOp (fun g => (idemOf A.X).coeff g) ∘ₗ toForms h fw (ι i) (z i)
  let θ : ∀ v i, (Fin (srcDim A (ι i) (R.mu v) U ψ) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (O₁.nZ i) → D.what₂.LL) := fun v i =>
    if hr : ClassSumRational R (ι i) (R.mu v) U ψ (ph i) then (w i).symm.toLinearMap ∘ₗ hr.choose else 0
  have hw : ∀ i x, toForms h fw (ι i) (z i) ((w i).symm x) = x := fun i x => (w i).apply_symm_apply x
  let O' : OnObj S P oc :=
    { O₁ with
      U := U.comap inc
      ψ := charInt inc U ψ
      e := e
      V₀ := fun i => LinearMap.range (e i)
      Th0 := fun _ i => thetaEig h ((ι i : ℕ) + 1) (κ (ι i)) (z i) (U.comap inc) (charInt inc U ψ) fun g => ℓ i (inc g)
      ThJ := fun v i => (thetaBase R (ι i) U ψ (ph i) v (p v)).comap
        ((toForms h fw (ι i) (z i)).restrictScalars (𝓞 D.what₂.LL))
      X₃ := fun v i => ((thetaTuple R (ι i) U ψ (ph i) (R.mu v)).comap
        ((toForms h fw (ι i) (z i)).restrictScalars (𝓞 D.what₂.LL))).map ((e i).restrictScalars (𝓞 D.what₂.LL))
      nX := fun v i => srcDim A (ι i) (R.mu v) U ψ
      θ' := θ
      eX := fun v i => ((A.MtCSD (ι i) (R.mu v)).lvlOp (A.leftGroupActionLift (ι i) (R.mu v)) U ψ (idemOf A.X)).mulVecLin
      pr := fun v i => orthProj ((A.MtCSD (ι i) (R.mu v)).lvlH (A.leftGroupActionLift (ι i) (R.mu v)) U ψ)
        (perpOf ((A.MtCSD (ι i) (R.mu v)).lvlH (A.leftGroupActionLift (ι i) (R.mu v)) U ψ) (LinearMap.ker (θ v i)))
      Mt := fun v i => (A.MtCSD (ι i) (R.mu v)).lvlNab (A.leftGroupActionLift (ι i) (R.mu v)) U ψ }
  refine ⟨O', z, fun _ _ => LinearEquiv.refl _ _, hp, fun v i =>
    { Ms_eq := (H v i).Ms_eq, rho_eq := (H v i).rho_eq, Th_eq := (H v i).Th_eq, σ_eq := (H v i).σ_eq,
      ThK_eq := (H v i).ThK_eq, act_eq := hρ i, U_eq := rfl, ψ_eq := fun g hg => ?_,
      e_eq := LinearMap.ext fun x => hw i _, V₀_eq := rfl, Th0_eq := rfl, ThJ_eq := rfl, X₃_eq := rfl, Mt_eq := rfl,
      θ'_eq := fun hr x => ?_, eX_eq := rfl, pr_eq := ?_ }⟩
  · exact charInt_coe inc U ψ g hg
  · change adForm R (ι i) (toForms h fw (ι i) (z i) (θ v i x)) = _
    simp only [θ, dif_pos hr]
    exact (congrArg (adForm R (ι i)) (hw i _)).trans (hr.choose_spec x)
  · change orthProj _ (perpOf _ (LinearMap.ker (θ v i))) = orthProj _ (perpOf _ ((LinearMap.ker (θ v i)).map LinearMap.id))
    rw [Submodule.map_id]
end GlobalTheory.OnTies
