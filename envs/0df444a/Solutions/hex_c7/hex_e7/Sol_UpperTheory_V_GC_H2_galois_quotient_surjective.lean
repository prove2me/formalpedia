-- Prove2me | solution 1 for UpperTheory.V.GC.H2_galois_quotient_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:01:18.326868+00:00
-- url     : https://prove2.me/submissions/bc241b97-2ddb-4d16-9cd9-95140f8e5afd

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientEq
import Definitions.hex_31.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2RightExactModL
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientSurjective
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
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
import Theorems.hex_8c.hex_a2.Thm_UpperTheory_V_GC_H2_galois_quotient_eq
import Theorems.hex_78.hex_80.Thm_UpperTheory_V_GC_locEuler
import Theorems.hex_d1.hex_c1.Thm_UpperTheory_V_GC_local_second_cohomology_surjective_at_place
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
private theorem finrank_iInf_ker_add_sum_le_of_surjective {k V : Type} [Field k] [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι]
    (W U : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, AddCommGroup (U i)]
    [∀ i, Module k (U i)] (hV : Module.Finite k V) (hW : ∀ i, Module.Finite k (W i))
    (r : ∀ i, V →ₗ[k] W i) (f : ∀ i, W i →ₗ[k] U i) (hf : ∀ i, Function.Surjective (f i))
    (p : ∀ i, V →ₗ[k] U i) (hp : ∀ i, p i = (f i).comp (r i)) :
    finrank k (⨅ i, LinearMap.ker (p i) : Submodule k V) + ∑ i, finrank k (U i) ≤
      finrank k (⨅ i, LinearMap.ker (r i) : Submodule k V) + ∑ i, finrank k (W i) := by
  classical
  haveI := hV
  haveI := hW
  obtain rfl : p = fun i => (f i).comp (r i) := funext hp
  set X : Submodule k V := ⨅ i, LinearMap.ker ((f i).comp (r i)) with hX
  set Y : Submodule k V := ⨅ i, LinearMap.ker (r i) with hY
  have hmem : ∀ x : X, ∀ i, r i x ∈ LinearMap.ker (f i) := fun x i => by
    have := (Submodule.mem_iInf _).mp x.2 i
    simpa using this
  let g : X →ₗ[k] (∀ i, LinearMap.ker (f i)) :=
    LinearMap.pi fun i => ((r i).comp X.subtype).codRestrict (LinearMap.ker (f i)) (fun x => hmem x i)
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : finrank k (LinearMap.range g) ≤ ∑ i, finrank k (LinearMap.ker (f i)) := by
    calc _ ≤ finrank k (∀ i, LinearMap.ker (f i)) := Submodule.finrank_le _
      _ = _ := Module.finrank_pi_fintype k
  have h3 : finrank k (LinearMap.ker g) ≤ finrank k Y := by
    let e : LinearMap.ker g →ₗ[k] Y := (X.subtype.comp (LinearMap.ker g).subtype).codRestrict Y (fun x => by
      have hx := LinearMap.mem_ker.mp x.2
      refine (Submodule.mem_iInf _).mpr fun i => ?_
      have := congrArg Subtype.val (congrFun hx i)
      exact this)
    refine LinearMap.finrank_le_finrank_of_injective (f := e) ?_
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)
  have h4 : ∀ i, finrank k (LinearMap.ker (f i)) + finrank k (U i) = finrank k (W i) := by
    intro i
    have := LinearMap.finrank_range_add_finrank_ker (f i)
    rw [LinearMap.range_eq_top.mpr (hf i), finrank_top] at this
    omega
  have h5 : ∑ i, finrank k (LinearMap.ker (f i)) + ∑ i, finrank k (U i) = ∑ i, finrank k (W i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h4 i
  omega
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
namespace UpperTheory.V.GC
theorem _root_.solution :
    Hypotheses₂ → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], IsTotallyReal F → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (π : G F Ω →* Γ) (h : GLink l S K π) (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k Γ M), ContAction ρ →
    ∀ c : InfinitePlace F → G F Ω, (∀ w, IsCCAt w (c w)) → ∀ (A : S → ValuationSubring Ω), (∀ v, IsPlaceOver (A v) v.1) → Loc.H0dual (cycF F Ω l k) (ρ.comp π) = ⊥ →
    ∀ (Q : S → Type) [∀ v, AddCommGroup (Q v)] [∀ v, Module k (Q v)] [∀ v, TopologicalSpace (Q v)] [∀ v, DiscreteTopology (Q v)] (σ : ∀ v, Representation k (Dec (F := F) (A v)) (Q v)) (q : ∀ v, M →ₗ[k] Q v)
    (hq : ∀ v s m, q v (ρ ((π.comp (Dec (F := F) (A v)).subtype) s) m) = σ v s (q v m)), (∀ v, Function.Surjective (q v)) →
    finrank k (⨅ v, LinearMap.ker (compatiblePairH2 ρ (σ v) (π.comp (Dec (F := F) (A v)).subtype) (h.cont.comp continuous_subtype_val) (q v) continuous_of_discreteTopology (hq v)) : Submodule k (H2 ρ)) +
      ∑ v, finrank k (H2 (σ v)) + finrank k (H0 ρ) + finrank ℚ F * finrank k M ≤ finrank k (H1 ρ) + ∑ w, finrank k (LinearMap.ker (ρ (π (c w)) - 1)) := by
  intro P F Ω _ _ _ _ _ l _ hF S K Γ _ _ _ _ _ _ π h k _ _ _ M _ _ _ _ _ ρ hρ c hc A hA hdual Q _ _ _ _ σ q hq hsurj
  obtain ⟨_, hfin2, hG⟩ := H2_galois_quotient_eq P F Ω l hF S K Γ π h k M ρ hρ c hc A hA
  rw [hdual, finrank_bot, add_zero] at hG
  have hcv : ∀ v : S, Continuous (π.comp (Dec (F := F) (A v)).subtype) :=
    fun v => h.cont.comp continuous_subtype_val
  have hρv : ∀ v : S, ReciprocityTheory.Gal.ContAction (ρ.comp (π.comp (Dec (F := F) (A v)).subtype)) :=
    fun v => hρ.comp (((hcv v).comp continuous_fst).prodMk continuous_snd)
  have hfinv : ∀ v : S, Module.Finite k (H2 (ρ.comp (π.comp (Dec (F := F) (A v)).subtype))) :=
    fun v => (locEuler P.lf P.lt P.le F Ω l v.1 (A v) (hA v) k M _ (hρv v)).2.1
  have hontov : ∀ v : S, Function.Surjective (mapH2 (ρ.comp (π.comp (Dec (F := F) (A v)).subtype)) (σ v) (q v)
      continuous_of_discreteTopology (hq v)) :=
    fun v => local_second_cohomology_surjective_at_place P.lf F Ω l v.1 (A v) (hA v) k M (Q v) _ (σ v) (hρv v) (q v) (hq v) (hsurj v)
  have key := finrank_iInf_ker_add_sum_le_of_surjective (k := k) (V := H2 ρ)
    (fun v : S => H2 (ρ.comp (π.comp (Dec (F := F) (A v)).subtype))) (fun v => H2 (σ v)) hfin2 hfinv
    (fun v => resH2 ρ _ (hcv v))
    (fun v => mapH2 _ (σ v) (q v) continuous_of_discreteTopology (hq v)) hontov
    (fun v => compatiblePairH2 ρ (σ v) (π.comp (Dec (F := F) (A v)).subtype) (h.cont.comp continuous_subtype_val)
      (q v) continuous_of_discreteTopology (hq v))
    (fun v => Submodule.linearMap_qext _ (LinearMap.ext fun f => rfl))
  unfold Sha2 at hG
  beta_reduce at hG key
  omega
end UpperTheory.V.GC
