-- Prove2me | solution 1 for UpperTheory.exists_crystalline_triangular_lift_of_mem_finiteCocycles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:08:04.455693+00:00
-- url     : https://prove2.me/submissions/824d1862-b96e-4496-9b40-06005fd6d0a0

import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_34.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PosExact
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_7e.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmRes
import Definitions.hex_aa.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineExtensionIffMemFiniteCocycles
import Definitions.hex_ed.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineUpperTriangularIffMemFiniteCocycles
import Definitions.hex_39.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiltByRestrictScalarsOfResidualCharacters
import Definitions.hex_31.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCrystallineTriangularLiftOfMemFiniteCocycl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
import Theorems.hex_60.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_ctr_tmul
import Theorems.hex_36.hex_fa.Thm_UpperTheory_V_Loc_chRep_apply
import Theorems.hex_58.hex_c8.Thm_UpperTheory_V_Loc_characterExtensionRep_apply
import Theorems.hex_5e.hex_54.Thm_UpperTheory_V_Loc_contAction_chRep
import Theorems.hex_ac.hex_9e.Thm_UpperTheory_V_Loc_contAction_charExtension_of_continuous_cocycle
import Theorems.hex_ae.hex_d2.Thm_UpperTheory_V_Loc_contConstSMul_alg
import Theorems.hex_dd.hex_51.Thm_UpperTheory_V_Loc_cont_char_div
import Theorems.hex_59.hex_b7.Thm_UpperTheory_V_Loc_crUnr
import Theorems.hex_e1.hex_07.Thm_UpperTheory_V_Loc_isCrys_isDR_restrict_openSubgroup
import Theorems.hex_b2.hex_e2.Thm_UpperTheory_V_Loc_posExact
import Theorems.hex_2c.hex_12.Thm_UpperTheory_V_Loc_twist_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_5d.hex_0e.Thm_UpperTheory_filtBy_restrictScalars_of_residual_characters
import Theorems.hex_25.hex_6d.Thm_UpperTheory_isCrystalline_extension_iff_mem_finiteCocycles
import Theorems.hex_39.hex_59.Thm_UpperTheory_isCrystalline_upperTriangular_iff_mem_finiteCocycles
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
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
attribute [local simp] UpperTheory.V.Loc.PosPhi.ctr_tmul
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module Topology UpperTheory.V.Loc UpperTheory.V.U3
private theorem mem_ker_smul {B E : Type} [CommRing B] [CommRing E] (π : B →+* E) (u v : B) (hu : π u = 0)
    (hv : π v = 0) : ((u, v) : B × B) ∈ (RingHom.ker π) • (⊤ : Submodule B (B × B)) := by
  have h : ((u, v) : B × B) = u • ((1, 0) : B × B) + v • ((0, 1) : B × B) := by simp
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem_smul hu trivial) (Submodule.smul_mem_smul hv trivial)
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module Topology UpperTheory.V.Loc UpperTheory.V.U3
namespace UpperTheory
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [TopologicalSpace B] [IsModuleTopology ℚ_[l] B] [IsTopologicalRing B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) {e : ℕ} {ψ : G →* Eˣ} {κ : Fin 3 → G →* Bˣ}, Chars φ π e ψ κ → ∀ x ∈ UpperTheory.V.Loc.finiteCocycles φ (chRep (κ 0 / κ 1)), ∀ y ∈ UpperTheory.V.Loc.finiteCocycles φ (chRep (κ 1 / κ 2)), (∀ g, π (x g) = 0) → ∃ (z : G → B) (ρ : G →* GL (Fin 3) B), Continuous z ∧ (∀ g, (ρ g : Matrix (Fin 3) (Fin 3) B) = triM (fun i => κ i g) (x g) (y g) (z g)) ∧ IsCr φ (colRep ρ) := by
  intro hP l _ G _ _ _ φ hφ E _ _ _ _ _ B _ _ _ _ _ _ _ _ _ _ π hπ e ψ κ hκ x hx y hy hx0
  haveI : ContinuousConstSMul E B := contConstSMul_alg E
  haveI : Module.Finite E B := Module.Finite.of_restrictScalars_finite ℚ_[l] E B
  have hxc : Continuous x := hx.1.1
  have hyc : Continuous y := hy.1.1
  have hxm : ∀ g h, x (g * h) = x g + ((κ 0 / κ 1) g : Bˣ) * x h := hx.1.2
  have hym : ∀ g h, y (g * h) = y g + ((κ 1 / κ 2) g : Bˣ) * y h := hy.1.2
  have hab : (κ 0 / κ 2) / (κ 1 / κ 2) = κ 0 / κ 1 := div_div_div_cancel_right _ _ _
  have hxm' : ∀ g h, x (g * h) = x g + (((κ 0 / κ 2) / (κ 1 / κ 2)) g : Bˣ) * x h := by rw [hab]; exact hxm
  have hcr : ∀ i, IsCr φ (chRep (κ i)) := fun i =>
    crUnr φ hφ _ (contAction_chRep (hκ.cont i)) (e * wt1 i) fun g hg v => by
      rw [chRep_apply, hκ.ine g hg, smul_eq_mul]
  have hcd : ∀ i j, Continuous fun g => (((κ i / κ j) g : Bˣ) : B) := fun i j => cont_char_div (hκ.cont i) (hκ.cont j)
  have hcr' : ∀ i j, IsCr φ (chRep (κ i / κ j)) := fun i j =>
    crUnr φ hφ _ (contAction_chRep (hcd i j)) (e * wt1 i - e * wt1 j) fun g hg v => by
      rw [chRep_apply, MonoidHom.div_apply, hκ.ine g hg, hκ.ine g hg, smul_eq_mul, zpow_sub, div_eq_mul_inv]
  have hred : ∀ i j g, π (((κ i / κ j) g : Bˣ) : B) = ((ψ g ^ (wt1 i - wt1 j) : Eˣ) : E) := fun i j g => by
    have h1 : (((κ i / κ j) g : Bˣ) : B) * κ j g = κ i g := by
      rw [← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]
    have h2 := congrArg π h1
    rw [map_mul, hκ.red, hκ.red] at h2
    rw [zpow_sub, Units.val_mul, ← h2, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  let T := ext2 (κ 0 / κ 2) (κ 1 / κ 2) x hxm'
  have hTc : ContAction T := contAction_charExtension_of_continuous_cocycle (hcd 0 2) (hcd 1 2) hxm' hxc
  have hTcr : IsCr φ T :=
    (UpperTheory.isCrystalline_extension_iff_mem_finiteCocycles φ hφ _ _ (hcd 0 2) (hcd 1 2) x hxm' hxc (hcr' 0 2) (hcr' 1 2)).2 (by rw [hab]; exact hx)
  have hTdr : IsDr φ (resCoef E T) := (isCrys_isDR_restrict_openSubgroup φ hφ T hTc).1 hTcr
  have hwt : ∀ n : ℕ, 1 ≤ n → ψ ^ n ∈ {κ : G →* Eˣ | ∃ w : ℤ, 1 ≤ w ∧ HasWeight φ κ w} := fun n hn =>
    ⟨((e * n : ℕ) : ℤ), by exact_mod_cast Nat.mul_pos hκ.e_pos hn, ⊤, by simp, fun g _ hg => by
      rw [MonoidHom.pow_apply, hκ.wt g hg, zpow_natCast, pow_mul]⟩
  have hTf : FiltBy (resCoef E T) {κ | ∃ w : ℤ, 1 ≤ w ∧ HasWeight φ κ w} := by
    refine UpperTheory.filtBy_restrictScalars_of_residual_characters π hπ T _ (ι := Fin 2) ![(1, 0), (0, 1)] ![ψ ^ 2, ψ ^ 1] ?_ ?_ ?_
    · rw [eq_top_iff]
      rintro ⟨u, v⟩ -
      have h : ((u, v) : B × B) = u • ((1, 0) : B × B) + v • ((0, 1) : B × B) := by simp
      rw [h]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · intro j
      fin_cases j
      · exact hwt 2 (by norm_num)
      · exact hwt 1 le_rfl
    · intro g j
      have a1 := hred 0 2 g
      have a2 := hred 1 2 g
      have w1 : wt1 0 - wt1 2 = ((2 : ℕ) : ℤ) := by decide
      have w2 : wt1 1 - wt1 2 = ((1 : ℕ) : ℤ) := by decide
      rw [w1, zpow_natCast] at a1
      rw [w2, zpow_natCast] at a2
      fin_cases j
      · refine mem_ker_smul (π : B →+* E) _ _ ?_ ?_
        · change π (((κ 0 / κ 2) g : Bˣ) * 1 + x g * ((κ 1 / κ 2) g : Bˣ) * 0 - ((ψ g ^ 2 : Eˣ) : E) • (1 : B)) = 0
          rw [mul_one, mul_zero, add_zero, map_sub, a1, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
        · change π (((κ 1 / κ 2) g : Bˣ) * 0 - ((ψ g ^ 2 : Eˣ) : E) • (0 : B)) = 0
          rw [mul_zero, smul_zero, sub_zero, map_zero]
      · refine mem_ker_smul (π : B →+* E) _ _ ?_ ?_
        · change π (((κ 0 / κ 2) g : Bˣ) * 0 + x g * ((κ 1 / κ 2) g : Bˣ) * 1 - ((ψ g ^ 1 : Eˣ) : E) • (0 : B)) = 0
          rw [mul_one, mul_zero, zero_add, smul_zero, sub_zero, map_mul, hx0, zero_mul]
        · change π (((κ 1 / κ 2) g : Bˣ) * 1 - ((ψ g ^ 1 : Eˣ) : E) • (1 : B)) = 0
          rw [mul_one, map_sub, a2, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
  obtain ⟨c, hc, hcy⟩ := (posExact hP φ hφ (resCoef E T) (resCoef E (chRep (κ 1 / κ 2))) hTc
    (contAction_chRep (hcd 1 2)) ⟨hTdr, hTf⟩ (LinearMap.snd E B B) (fun g v => rfl)).1 Prod.snd_surjective y hy
  have hcT : c ∈ UpperTheory.V.Loc.finiteCocycles φ T := hc
  have hc2 : ∀ g, (c g).2 = y g := fun g => congrFun hcy g
  have hzc : Continuous fun g => (c g).1 := hcT.1.1.fst
  have hzm : ∀ g h, (c (g * h)).1 =
      (c g).1 + (((κ 0 / κ 2) g : Bˣ) * (c h).1 + x g * ((κ 1 / κ 2) g : Bˣ) * y h) := fun g h => by
    rw [← hc2 h]
    exact congrArg Prod.fst (hcT.1.2 g h)
  let ρ := (triHom κ x y (fun g => (c g).1) hxm hym hzm).toHomUnits
  refine ⟨fun g => (c g).1, ρ, hzc, fun g => rfl, ?_⟩
  have h01 : IsCr φ (ext2 (κ 0) (κ 1) x hxm) :=
    (UpperTheory.isCrystalline_extension_iff_mem_finiteCocycles φ hφ _ _ (hκ.cont 0) (hκ.cont 1) x hxm hxc (hcr 0) (hcr 1)).2 hx
  refine (UpperTheory.isCrystalline_upperTriangular_iff_mem_finiteCocycles φ hφ κ hκ.cont x y _ ρ hxc hyc hzc (fun g => rfl) hxm h01 (hcr 2)).2 ?_
  have hT : twist (κ 2)⁻¹ (ext2 (κ 0) (κ 1) x hxm) = T := by
    refine MonoidHom.ext fun g => LinearMap.ext fun v => ?_
    rw [twist_apply, characterExtensionRep_apply, characterExtensionRep_apply]
    simp only [div_eq_mul_inv, MonoidHom.mul_apply, Units.val_mul, Prod.smul_mk, smul_eq_mul]
    ext <;> simp only [] <;> ring
  have hc' : (fun g => ((c g).1, y g)) = c := funext fun g => by rw [← hc2 g]
  rw [hT, hc']
  exact hcT
end UpperTheory
