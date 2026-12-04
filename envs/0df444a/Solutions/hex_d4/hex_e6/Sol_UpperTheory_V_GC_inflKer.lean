-- Prove2me | solution 1 for UpperTheory.V.GC.inflKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:04:40.436561+00:00
-- url     : https://prove2.me/submissions/4e362e85-88dd-4411-a1d4-29b476e29175

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_59.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_InflKer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_8b.hex_bf.Thm_ReciprocityTheory_AnForm_R_IntegerToRational_comap_map_eq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
namespace UpperTheory.V.GC
private theorem inflKer_lin {k W P H : Type} [Field k] [AddCommGroup W] [Module k W] [AddCommGroup P] [Module k P]
    [AddCommGroup H] [Module k H] [Module.Finite k P] (r : W →ₗ[k] P) (τ : W →ₗ[k] H)
    (h : LinearMap.ker r ≤ LinearMap.ker τ) (U : Submodule k P) (hU : U ≤ (LinearMap.ker τ).map r) :
    Module.Finite k (LinearMap.range τ) ∧ finrank k (LinearMap.range τ) + finrank k U ≤ finrank k P := by
  let K := (LinearMap.ker τ).map r
  let s : W →ₗ[k] P ⧸ K := K.mkQ.comp r
  have hs : LinearMap.ker s = LinearMap.ker τ := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq, sup_eq_left.2 h]
  have e : LinearMap.range s ≃ₗ[k] LinearMap.range τ :=
    s.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hs).trans τ.quotKerEquivRange)
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, ← K.finrank_quotient_add_finrank]
  exact add_le_add (Submodule.finrank_le _) (Submodule.finrank_mono hU)
section
variable {Γ' Γ k M : Type} [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [Group Γ] [TopologicalSpace Γ]
  [Field k] [AddCommGroup M] [Module k M] [TopologicalSpace M] [DiscreteTopology M]
  (p : Γ' →* Γ) (hp : Continuous p) (ρ : Representation k Γ M)
private theorem inflW_desc [CompactSpace Γ'] [T2Space Γ] (hp : Continuous p) (hs : Function.Surjective p)
    (S : Set Γ') (hS : p.ker = (Subgroup.normalClosure S).topologicalClosure) (x : inflW p ρ)
    (hx : ∀ s ∈ S, x.1.2 s = 0) : ∃ b : Γ → M, Continuous b ∧ ∀ g, b (p g) = x.1.2 g := by
  let N : Subgroup Γ' :=
    { carrier := {n | p n = 1 ∧ x.1.2 n = 0}
      one_mem' := ⟨map_one _, x.2.2.1⟩
      mul_mem' := by
        rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
        exact ⟨by simp [a1, b1], by rw [(inflW_mul p ρ x a a1 b).1, a2, b2, add_zero]⟩
      inv_mem' := by
        rintro a ⟨a1, a2⟩
        refine ⟨by simp [a1], ?_⟩
        have := (inflW_mul p ρ x a a1 a⁻¹).1
        rw [mul_inv_cancel, x.2.2.1, a2, zero_add] at this
        exact this.symm }
  haveI : N.Normal := ⟨fun n hn g => ⟨by simp [hn.1], by rw [inflW_conj p ρ x n hn.1, hn.2, map_zero]⟩⟩
  have hc : IsClosed (N : Set Γ') :=
    (isClosed_eq hp continuous_const).inter (isClosed_eq x.2.1 continuous_const)
  have hN : p.ker ≤ N := by
    rw [hS]
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal fun s h => ⟨?_, hx s h⟩) hc
    have : s ∈ p.ker := hS ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure h)
    exact this
  have hb : ∀ g, x.1.2 (Function.surjInv hs (p g)) = x.1.2 g := fun g => by
    have h1 : p (g⁻¹ * Function.surjInv hs (p g)) = 1 := by simp [Function.surjInv_eq hs]
    have := (inflW_mul p ρ x _ h1 g).2
    rw [mul_inv_cancel_left, (hN h1).2, map_zero, add_zero] at this
    exact this
  refine ⟨fun γ => x.1.2 (Function.surjInv hs γ), ?_, hb⟩
  rw [(hp.isClosedMap.isQuotientMap hp hs).continuous_iff]
  exact x.2.1.congr fun g => (hb g).symm
omit [IsTopologicalGroup Γ'] in
private theorem inflW_range :
    LinearMap.range ((Submodule.mkQ _ : Z2 ρ →ₗ[k] H2 ρ) ∘ₗ LinearMap.fst _ _ _ ∘ₗ (inflW p ρ).subtype) =
      LinearMap.ker (resH2 ρ p hp) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ((separated_dvr_second_cohomology_mem _ _).2 ⟨x.1.2, x.2.1, ?_⟩)
    funext q
    exact x.2.2.2 q.1 q.2
  · intro y hy
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨β, hβ, he⟩ := (separated_dvr_second_cohomology_mem _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 hy)
    have he' : ∀ g h, ρ (p g) (β h) - β (g * h) + β g = z.1 (p g, p h) := fun g h => congrFun he (g, h)
    let c : Z2 ρ := ⟨fun q => ρ q.1 (β 1), ?_, fun g h k => by simp⟩
    · refine ⟨⟨(z - c, fun g => β g - β 1), hβ.sub continuous_const, sub_self _, fun g h => ?_⟩, ?_⟩
      · simp only [c, Submodule.coe_sub, Pi.sub_apply, ← he', map_sub]
        abel
      · refine (Submodule.Quotient.eq _).2 ((separated_dvr_second_cohomology_mem _ _).2 ⟨fun _ => -β 1, continuous_const, ?_⟩)
        funext q
        simp [c, d1]
    · have h1 : β 1 = z.1 (1, 1) := by simpa using he' 1 1
      have h2 : ∀ g, ρ g (z.1 (1, 1)) = z.1 (g, 1) := fun g => by
        have := z.2.2 g 1 1
        simp only [mul_one, sub_add_cancel] at this
        exact sub_eq_zero.1 this
      simp only [h1, h2]
      exact z.2.1.comp (continuous_fst.prodMk continuous_const)
end
end UpperTheory.V.GC
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
namespace UpperTheory.V.GC
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (Γ' : Type) [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ'] [T2Space Γ'] [TotallyDisconnectedSpace Γ'] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (p : Γ' →* Γ) (hp : Continuous p), Function.Surjective p →
    ∀ (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k Γ M), ContAction ρ → ∀ (T : Type) [Fintype T] (Dq Jq : T → Subgroup Γ'), p.ker = (Subgroup.normalClosure (⋃ q, (Jq q : Set Γ'))).topologicalClosure →
    (∀ q, Module.Finite k (eqHom (ρ.comp p) (Dq q) (Jq q))) → Module.Finite k (H1 (ρ.comp p)) →
    Module.Finite k (H1 ρ) ∧ Module.Finite k (LinearMap.ker (resH2 ρ p hp)) ∧
    finrank k (LinearMap.ker (resH2 ρ p hp)) + finrank k (H1 (ρ.comp p)) ≤ finrank k (H1 ρ) + ∑ q, finrank k (eqHom (ρ.comp p) (Dq q) (Jq q)) := by
  intro l _ Γ' _ _ _ _ _ _ Γ _ _ _ _ _ _ p hp hs k _ _ _ M _ _ _ _ _ ρ _ T _ Dq Jq hker hfin hH
  have hJ : ∀ q, Jq q ≤ p.ker := fun q s h =>
    hker ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_iUnion.2 ⟨q, h⟩))
  let r := inflR p ρ Dq Jq hJ
  have hd : ∀ x, r x = 0 → ∃ b : Γ → M, Continuous b ∧ ∀ g, b (p g) = x.1.2 g := fun x hx =>
    inflW_desc p ρ hp hs _ hker x fun s h => by
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 h
      exact congrFun (congrArg Subtype.val (congrFun hx q)) ⟨s, hq⟩
  have hinj : Function.Injective (resH1 ρ p hp) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 hy)
    refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_coboundaries1 _ _).2 ⟨m, fun g => ?_⟩)
    obtain ⟨g, rfl⟩ := hs g
    exact hm g
  haveI hF : Module.Finite k (H1 ρ) := Module.Finite.of_injective _ hinj
  let r1 : H1 (ρ.comp p) →ₗ[k] ∀ q, eqHom (ρ.comp p) (Dq q) (Jq q) :=
    Submodule.liftQ _ (r.comp (inflJ p ρ)) fun f hf => by
      obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 hf
      funext q
      refine Subtype.ext (funext fun j => (hm j).trans ?_)
      have : p j = 1 := hJ q j.2
      simp [this]
  have hk1 : LinearMap.ker r1 ≤ LinearMap.range (resH1 ρ p hp) := by
    intro y hy
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b, hb, he⟩ := hd (inflJ p ρ z) hy
    refine ⟨Submodule.Quotient.mk ⟨b, hb, fun g h => ?_⟩, congrArg _ (Subtype.ext (funext he))⟩
    obtain ⟨g, rfl⟩ := hs g
    obtain ⟨h, rfl⟩ := hs h
    rw [← map_mul, he, he, he]
    exact z.2.2 g h
  obtain ⟨h1, h2⟩ := inflKer_lin r
    ((Submodule.mkQ _ : Z2 ρ →ₗ[k] H2 ρ) ∘ₗ LinearMap.fst _ _ _ ∘ₗ (inflW p ρ).subtype) (fun x hx => by
      obtain ⟨b, hb, he⟩ := hd x hx
      refine (Submodule.Quotient.mk_eq_zero _).2 ((separated_dvr_second_cohomology_mem _ _).2 ⟨b, hb, ?_⟩)
      funext ⟨g, h⟩
      obtain ⟨g, rfl⟩ := hs g
      obtain ⟨h, rfl⟩ := hs h
      rw [d1_apply, ← map_mul, he, he, he]
      exact x.2.2.2 g h) (LinearMap.range r1) (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨inflJ p ρ z, (Submodule.mkQ _).map_zero, rfl⟩)
  rw [inflW_range p hp ρ] at h1 h2
  refine ⟨hF, h1, ?_⟩
  rw [Module.finrank_pi_fintype] at h2
  have h3 := r1.finrank_range_add_finrank_ker
  have h4 := (Submodule.finrank_mono hk1).trans (LinearMap.finrank_range_le _)
  have h5 : finrank k (H1 (ρ.comp p)) ≤ finrank k (LinearMap.range r1) + finrank k (H1 ρ) :=
    h3.symm.le.trans (Nat.add_le_add_left h4 _)
  refine (Nat.add_le_add_left h5 _).trans ?_
  rw [← add_assoc, add_comm]
  exact Nat.add_le_add_left h2 _
end UpperTheory.V.GC
