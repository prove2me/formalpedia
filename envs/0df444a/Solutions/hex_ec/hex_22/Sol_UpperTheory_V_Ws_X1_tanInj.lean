-- Prove2me | solution 1 for UpperTheory.V.Ws.X1.tanInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:01:12.104654+00:00
-- url     : https://prove2.me/submissions/52aaad0a-1d7d-4458-b0f0-2115d7dd774f

import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
import Definitions.hex_43.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_TanInj
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
import Theorems.hex_4e.hex_4b.Thm_UpperTheory_V_Alg_co_res
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_54.hex_33.Thm_UpperTheory_V_GradeZeroInterpolatingElement_grp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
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
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
section Dual
variable {k : Type} [CommRing k]
private theorem dm_fst (A B : M4 k) (i j : Fin 4) : (dm A B i j).fst = A i j := by simp [dm]
private theorem dm_adj (A B : M4 k) : adj (dm A B) = dm (adj A) (adj B) := by
  ext i j
  · simp [dm, adj_apply]
  · simp [dm, adj_apply, mul_comm]
private theorem dm_zero {A B : M4 k} {i j : Fin 4} (hA : A i j = 0) (hB : B i j = 0) : dm A B i j = 0 := by
  simp [dm, hA, hB]
private theorem dm_inj {A B A' B' : M4 k} (h : dm A B = dm A' B') : B = B' := by
  ext i j
  have := congrArg (fun M => (M i j).snd) h
  simpa [dm] using this
private theorem dm_gsp {ν : k} {ν' : DualNumber k} (h1 : ν'.fst = ν) (h2 : ν'.snd = 0) {A X : M4 k}
    (hA : IsGSp ν A) (hX : X ∈ sp4 k) : IsGSp ν' (dm A (X * A)) := by
  have hXa : adj X = -X := hX
  have hA' : adj A * A = ν • 1 := hA
  have hadj : adj (X * A) = -(adj A * X) := by rw [(grp k).1, hXa, mul_neg]
  unfold IsGSp
  rw [dm_adj, dm_mul, hadj, hA']
  have h0 : adj A * (X * A) + -(adj A * X) * A = 0 := by
    rw [neg_mul, ← mul_assoc, add_neg_cancel]
  rw [h0]
  ext i j <;> by_cases hij : i = j <;> simp [dm, Matrix.one_apply, hij, h1, h2]
private theorem up_mul {A B : M4 k} (hA : IsUp A) (hB : IsUp B) : IsUp (A * B) := fun i j h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases lt_or_ge m i with hm | hm
  · rw [hA i m hm, zero_mul]
  · rw [hB m j (lt_of_lt_of_le h hm), mul_zero]
private theorem mul_adj {n : M4 k} (h : IsGSp 1 n) : n * adj n = 1 := by
  have h' : adj n * n = 1 := by simpa [IsGSp] using h
  exact mul_eq_one_comm.mp h'
private theorem dm_low {n Y : M4 k} (hn : IsLow n) (hY : Y ∈ sp4 k) (h : ∀ i j, i ≤ j → (adj n * Y * n) i j = 0) :
    IsLow (dm n (-Y * n)) := by
  have key : ∀ i j, i ≤ j → (Y * n) i j = 0 := by
    intro i j hij
    have e : Y * n = n * (adj n * Y * n) := by
      rw [← mul_assoc, ← mul_assoc, mul_adj hn.1, one_mul]
    rw [e, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge i l with hl | hl
    · rw [hn.2.2 i l hl, zero_mul]
    · rw [h l j (le_trans hl hij), mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · exact dm_gsp (ν := 1) (ν' := 1) (by simp) (by simp) hn.1 (Submodule.neg_mem _ hY)
  · intro i
    ext
    · simp [dm, hn.2.1 i]
    · simp [dm, neg_mul, key i i le_rfl]
  · intro i j hij
    ext
    · simp [dm, hn.2.2 i j hij]
    · simp [dm, neg_mul, key i j hij.le]
private theorem dm_flag {n r r' X Y : M4 k} (hn : IsGSp 1 n) (hY : Y ∈ sp4 k) (hr : r' * r = 1)
    (h1 : IsUp (adj n * r * n)) (h2 : IsUp (adj n * (X - (r * Y * r' - Y)) * n)) :
    IsUp (adj (dm n (-Y * n)) * dm r (X * r) * dm n (-Y * n)) := by
  have hnn : n * adj n = 1 := mul_adj hn
  have hY' : adj (-Y) = Y := by
    have : adj (-Y) = - -Y := Submodule.neg_mem _ hY
    rw [this, neg_neg]
  have hadjY : adj (-Y * n) = adj n * Y := by rw [(grp k).1, hY']
  rw [dm_adj, hadjY, dm_mul, dm_mul]
  have e1 : (adj n * (X - (r * Y * r' - Y)) * n) * (adj n * r * n)
      = adj n * ((X - (r * Y * r' - Y)) * r) * n := by
    calc _ = adj n * (X - (r * Y * r' - Y)) * (n * adj n) * r * n := by simp only [mul_assoc]
      _ = _ := by rw [hnn, mul_one]; simp only [mul_assoc]
  have e2 : (X - (r * Y * r' - Y)) * r = X * r - r * Y * (r' * r) + Y * r := by noncomm_ring
  rw [e2, hr, mul_one] at e1
  have e : adj n * r * (-Y * n) + (adj n * (X * r) + adj n * Y * r) * n
      = (adj n * (X - (r * Y * r' - Y)) * n) * (adj n * r * n) := by
    rw [e1]; noncomm_ring
  intro i j hij
  apply dm_zero
  · exact h1 i j hij
  · rw [e]
    exact up_mul h2 h1 i j hij
end Dual
private theorem res_dual (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsCO Λ (DualNumber (ResidueField Λ))]
    (x : DualNumber (ResidueField Λ)) : res Λ (DualNumber (ResidueField Λ)) x = x.fst := by
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective x.fst
  have hal : algebraMap Λ (DualNumber (ResidueField Λ)) a = TrivSqZeroExt.inl (IsLocalRing.residue Λ a) := rfl
  have hx : x = algebraMap Λ (DualNumber (ResidueField Λ)) a + TrivSqZeroExt.inr x.snd := by
    rw [hal]
    ext
    · simp [ha]
    · simp
  have hn : res Λ (DualNumber (ResidueField Λ)) (TrivSqZeroExt.inr x.snd) = 0 := by
    rw [res_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp
  rw [hx, map_add, hn, add_zero, AlgHom.commutes, hal]
  simp [ha]
private theorem lc_mat {Γ k : Type} [TopologicalSpace Γ] {f : Γ → M4 k} (h : ∀ i j, IsLocallyConstant fun g => f g i j) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hev : ∀ᶠ y in nhds x, ∀ i j, f y i j = f x i j := by
    simp only [Filter.eventually_all]
    intro i j
    exact (IsLocallyConstant.iff_eventually_eq _).mp (h i j) x
  filter_upwards [hev] with y hy
  ext i j
  exact hy i j
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.X1
theorem _root_.solution :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (Φ : Fr O Γ) (l : ℕ) [Fact l.Prime] {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] (a : O →+* Λ), Φ.Std l a → (∀ v, Φ.Mu v = ∅) → ∀ {Γb : Type} [Group Γb] [TopologicalSpace Γb] [IsTopologicalGroup Γb] [T2Space Γb] (π : Γ →* Γb), Φ.Quo π → ∀ c : PD Φ.ι Γ (ResidueField Λ), Φ.IsRes ((residue Λ).comp a) c → ∀ (R : Type) [CommRing R] [Algebra Λ R] [IsCO Λ R] (P : PD Φ.ι Γ R), Φ.IsDef a c P → ∀ (rb : Γb →* M4 (ResidueField Λ)) (hb : ∀ g, ∃ x, IsGSp x (rb g)), rb.comp π = c.r → ∃ f : TanC (Φ.loc π) (adSp rb hb) (fun v => bor (c.n v)) (fun v => nil (c.n v)) (π Φ.g0) (tor (ResidueField Λ)) → (R →ₐ[Λ] DualNumber (ResidueField Λ)), Function.Injective f := by
  intro O Γ _ _ _ _ _ _ Φ l _ Λ _ _ _ _ _ a hstd hmu Γb _ _ _ _ π hquo c hc R _ _ _ P hdef rb hb hrb
  haveI : IsCO Λ (DualNumber (ResidueField Λ)) := (co_res Λ).2
  have hrbg : ∀ g, rb (π g) = c.r g := fun g => by rw [← hrb]; rfl
  set T := TanC (Φ.loc π) (adSp rb hb) (fun v => bor (c.n v)) (fun v => nil (c.n v)) (π Φ.g0)
    (tor (ResidueField Λ)) with hT
  have memZ : ∀ x : T, x.1 ∈ UpperTheory.V.Fr.Z1C (Φ.loc π) (adSp rb hb) (fun v => bor (c.n v)) :=
    fun x => (Submodule.mem_inf.mp x.2).1
  have memP : ∀ x : T, x.1 ∈ (Submodule.comap (LinearMap.proj (π Φ.g0)) (tor (ResidueField Λ))).prod
      (Submodule.pi Set.univ (fun v => nil (c.n v))) :=
    fun x => (Submodule.mem_inf.mp x.2).2
  have hcoc : ∀ x : T, ∀ s t, (x.1.1 (s * t)).1 = (x.1.1 s).1 + rb s * (x.1.1 t).1 * rb s⁻¹ :=
    fun x s t => congrArg Subtype.val ((memZ x).2.1 s t)
  let P' : T → PD Φ.ι Γ (DualNumber (ResidueField Λ)) := fun x =>
    ⟨(dRep rb (fun g => (x.1.1 g).1) (hcoc x)).comp π, fun v => dm (c.n v) (-(x.1.2 v).1 * c.n v)⟩
  have hr' : ∀ x g, (P' x).r g = dm (c.r g) ((x.1.1 (π g)).1 * c.r g) := by
    intro x g
    show dm (rb (π g)) _ = _
    rw [hrbg]
  have hlift : ∀ x : T, Φ.Lifts a c (P' x) := by
    intro x
    have hZ := memZ x
    have hP := Submodule.mem_prod.mp (memP x)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro g
      rw [hr']
      exact dm_gsp rfl rfl (hc.pair.mult g) (x.1.1 (π g)).2
    · intro g hg
      have hπ : π g = 1 := by
        rw [← MonoidHom.mem_ker, hquo.ker]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hg)
      have h0 : (x.1.1 1).1 = 0 := by
        have h11 := hcoc x 1 1
        simp only [mul_one, inv_one, map_one, one_mul, left_eq_add] at h11
        exact h11
      rw [hr', ← hrbg, hπ, h0, zero_mul, map_one, dm_one]
    · rw [hr']
      intro i j hij
      apply dm_zero
      · exact hc.pair.nrm hij
      · have hX : Matrix.IsDiag (x.1.1 (π Φ.g0)).1 := hP.1
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : i = m
        · subst hm
          rw [hc.pair.nrm hij, mul_zero]
        · rw [hX hm, zero_mul]
    · intro v
      exact dm_low (hc.pair.low v) (x.1.2 v).2 (Submodule.mem_pi.mp hP.2 v (Set.mem_univ v))
    · intro v s hs
      rw [hr']
      have hZ3 := hZ.2.2 v ⟨s, hs⟩
      have hr1 : rb (π s)⁻¹ * c.r s = 1 := by rw [← hrbg, ← map_mul, inv_mul_cancel, map_one]
      have h2 : IsUp (adj (c.n v) * ((x.1.1 (π s)).1 - (c.r s * (x.1.2 v).1 * rb (π s)⁻¹ - (x.1.2 v).1)) * c.n v) := by
        rw [← hrbg s]
        exact hZ3
      exact dm_flag (hc.pair.low v).1 (x.1.2 v).2 hr1 (hc.pair.flag v s hs) h2
    · intro v s hs
      rw [hmu v] at hs
      exact absurd hs (Set.notMem_empty s)
    · intro i j N
      have hinj : Function.Injective (Ideal.Quotient.mk ((⊥ : Ideal (ResidueField Λ)) ^ 1)) := by
        intro u w huw
        rwa [Ideal.Quotient.eq, pow_one, Ideal.mem_bot, sub_eq_zero] at huw
      have hcr : IsLocallyConstant fun g => c.r g :=
        lc_mat fun i j => IsLocallyConstant.desc _ _ (hc.cont i j 1) hinj
      have hX : IsLocallyConstant fun g => (x.1.1 (π g)).1 :=
        (hZ.1.comp Subtype.val).comp_continuous hquo.cont
      have hall := IsLocallyConstant.comp₂ hcr hX
        (fun A B => Ideal.Quotient.mk ((maximalIdeal (DualNumber (ResidueField Λ))) ^ N) (dm A (B * A) i j))
      show IsLocallyConstant fun g => Ideal.Quotient.mk _ ((P' x).r g i j)
      simp only [hr']
      exact hall
    · apply PD.ext
      · ext g i j
        show res Λ _ ((P' x).r g i j) = c.r g i j
        rw [hr', res_dual, dm_fst]
      · funext v
        ext i j
        show res Λ _ (dm _ _ i j) = c.n v i j
        rw [res_dual, dm_fst]
  choose f hf using fun x => (hdef.2 _ (P' x) (hlift x)).exists
  refine ⟨f, fun x y hxy => ?_⟩
  have hP : P' x = P' y := by rw [← hf x, ← hf y, hxy]
  have hr := congrArg PD.r hP
  have hn := congrArg PD.n hP
  apply Subtype.ext
  apply Prod.ext
  · funext g'
    obtain ⟨g, rfl⟩ := hquo.onto g'
    apply Subtype.ext
    have e1 : (P' x).r g = (P' y).r g := DFunLike.congr_fun hr g
    rw [hr', hr'] at e1
    have e2 := dm_inj e1
    have hinv : c.r g * rb (π g)⁻¹ = 1 := by rw [← hrbg, ← map_mul, mul_inv_cancel, map_one]
    calc (x.1.1 (π g)).1 = (x.1.1 (π g)).1 * c.r g * rb (π g)⁻¹ := by rw [mul_assoc, hinv, mul_one]
      _ = (y.1.1 (π g)).1 * c.r g * rb (π g)⁻¹ := by rw [e2]
      _ = (y.1.1 (π g)).1 := by rw [mul_assoc, hinv, mul_one]
  · funext v
    apply Subtype.ext
    have e2 := dm_inj (congrFun hn v)
    have hinv : c.n v * adj (c.n v) = 1 := mul_adj (hc.pair.low v).1
    have e3 : (x.1.2 v).1 * c.n v = (y.1.2 v).1 * c.n v := by
      simpa only [neg_mul, neg_inj] using e2
    calc (x.1.2 v).1 = (x.1.2 v).1 * c.n v * adj (c.n v) := by rw [mul_assoc, hinv, mul_one]
      _ = (y.1.2 v).1 * c.n v * adj (c.n v) := by rw [e3]
      _ = (y.1.2 v).1 := by rw [mul_assoc, hinv, mul_one]
end UpperTheory.V.Ws.X1
