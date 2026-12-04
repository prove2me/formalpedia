-- Prove2me | solution 1 for UpperTheory.V.Loc.borLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:51:26.660168+00:00
-- url     : https://prove2.me/submissions/c9c08be7-c246-44fe-b536-b28fbe96f8d1

import Definitions.hex_71.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateRat
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply
import Definitions.hex_4d.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpBorLift
import Theorems.hex_e3.hex_45.Thm_UpperTheory_V_Loc_cocLift
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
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
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_IsConjOm_cyc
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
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


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc Topology
namespace UpperTheory.V.Loc.SpBor
open UpperTheory.V.GradeZeroInterpolatingElement Matrix
variable {B B' : Type} [CommRing B] [CommRing B']
private theorem bor_mul (α β u a b c d α' β' u' a' b' c' d' : B) :
    bor α β u a b c d * bor α' β' u' a' b' c' d' =
      bor (α * α') (β * β') (u * u') (a + α * a') (b + β * b') (c + α * β * c' + a * β * b')
        (d + α * α * β * d' + (a * α * β * (c' - a' * b') - c * α * a')) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bor, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private theorem bor_one : bor (1 : B) 1 1 0 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bor]
private theorem bor_gsp (α β u a b c d : B) : IsGSp (α * α * β * u * u) (bor α β u a b c d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bor, Matrix.mul_apply, Fin.sum_univ_four, adj_apply, sgn, Fin.rev] <;> ring
private theorem bor_map (p : B →+* B') (α β u a b c d : B) :
    (bor α β u a b c d).map p = bor (p α) (p β) (p u) (p a) (p b) (p c) (p d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bor]
private theorem bor_inj {α β u a b c d a' b' c' d' : B} (hα : IsUnit α) (hβ : IsUnit β) (hu : IsUnit u)
    (h : bor α β u a b c d = bor α β u a' b' c' d') : a = a' ∧ b = b' ∧ c = c' ∧ d = d' :=
  ⟨((hα.mul hβ).mul hu).mul_right_cancel (congrFun (congrFun h 0) 1),
    (hα.mul hu).mul_right_cancel (congrFun (congrFun h 1) 2),
    (hα.mul hu).mul_right_cancel (congrFun (congrFun h 0) 2), hu.mul_right_cancel (congrFun (congrFun h 0) 3)⟩
private theorem bor_of {α β u α' β' u' ν : B} (hα : α * α' = 1) (hβ : β * β' = 1) (hu : u * u' = 1) (T : M4 B)
    (hl : ∀ i j, j < i → T i j = 0) (h0 : T 0 0 = α * α * β * u) (h1 : T 1 1 = α * β * u) (h2 : T 2 2 = α * u)
    (h3 : T 3 3 = u) (hT : IsGSp ν T) :
    T = bor α β u (T 0 1 * (α' * β' * u')) (T 1 2 * (α' * u')) (T 0 2 * (α' * u')) (T 0 3 * u') := by
  have e1 := congrFun (congrFun hT 0) 1
  have e2 := congrFun (congrFun hT 0) 2
  have l10 := hl 1 0 (by decide)
  have l20 := hl 2 0 (by decide)
  have l30 := hl 3 0 (by decide)
  have l21 := hl 2 1 (by decide)
  have l31 := hl 3 1 (by decide)
  have l32 := hl 3 2 (by decide)
  simp [Matrix.mul_apply, Fin.sum_univ_four, adj_apply, sgn, Fin.rev, l21, l31, l32, h1, h2, h3] at e1 e2
  have k1 : α' * β' * u' * (α * β * u) = 1 := by linear_combination (β * β' * u * u') * hα + (u * u') * hβ + hu
  have k2 : α' * u' * (α * u) = 1 := by linear_combination (u * u') * hα + hu
  have f1 : T 2 3 = -(T 0 1 * (α' * β' * u')) * u := by
    linear_combination (α' * β' * u') * e1 - T 2 3 * k1
  have f2 : T 1 3 = (T 0 2 * (α' * u') - T 0 1 * (α' * β' * u') * (T 1 2 * (α' * u'))) * u := by
    rw [f1] at e2
    linear_combination (-(α' * u')) * e2 - T 1 3 * k2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bor, l10, l20, l30, l21, l31, l32, h0, h1, h2, h3, f1, f2]
  · rw [mul_assoc, k1, mul_one]
  · rw [mul_assoc, k2, mul_one]
  · rw [mul_assoc, mul_comm u', hu, mul_one]
  · rw [mul_assoc, k2, mul_one]
private theorem bor_cont {X : Type} [TopologicalSpace X] [TopologicalSpace B] [IsTopologicalRing B]
    {α β u a b c d : X → B} (hα : Continuous α) (hβ : Continuous β) (hu : Continuous u) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (i j : Fin 4) :
    Continuous fun x => bor (α x) (β x) (u x) (a x) (b x) (c x) (d x) i j := by
  fin_cases i <;> fin_cases j <;> simp [bor] <;> fun_prop
end UpperTheory.V.Loc.SpBor
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc Topology
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Loc.SpBor
namespace UpperTheory.V.Loc
theorem _root_.solution (hP : LocalPublishedTheorems) {v l : ℕ} [Fact v.Prime] [Fact l.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ v) (hφ : IsOpenEmbedding φ)
    {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [TopologicalSpace B] [IsModuleTopology ℚ_[l] B]
    [IsTopologicalRing B]
    {B' : Type} [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [TopologicalSpace B']
    [IsModuleTopology ℚ_[l] B'] [IsTopologicalRing B']
    (p : B →ₐ[ℚ_[l]] B') (hp : Function.Surjective p) (α β u : G →* B) (hα : Continuous α) (hβ : Continuous β)
    (hu : Continuous u)
    (h0 : ∀ χ ∈ [α, β, α * β, α * α * β], ∃ g, IsUnit (χ g - algebraMap ℚ_[l] B ((cyc v l (φ g) : ℤ_[l]ˣ) : ℤ_[l])))
    (T' : G →* M4 B') (hT : ∀ i j, Continuous fun g => T' g i j) (hl : ∀ g i j, j < i → T' g i j = 0)
    (hd : ∀ g i, T' g i i = p (![α g * α g * β g * u g, α g * β g * u g, α g * u g, u g] i))
    (hG : ∀ g, ∃ ν, IsGSp ν (T' g)) :
    ∃ T : G →* M4 B, (∀ i j, Continuous fun g => T g i j) ∧ (∀ g i j, j < i → T g i j = 0) ∧
      (∀ g i, T g i i = ![α g * α g * β g * u g, α g * β g * u g, α g * u g, u g] i) ∧
      (∀ g, IsGSp (α g * α g * β g * u g * u g) (T g)) ∧ ∀ g, (T g).map p = T' g := by
  have hpc : Continuous p := IsModuleTopology.continuous_of_linearMap p.toLinearMap
  have hi : ∀ (χ : G →* B) g, p (χ g) * p (χ g⁻¹) = 1 := fun χ g => by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  have hun : ∀ (χ : G →* B) g, IsUnit (p (χ g)) := fun χ g => IsUnit.of_mul_eq_one _ (hi χ g)
  obtain ⟨a', b', c', d', ha', hb', hc', hd', hT'⟩ : ∃ a' b' c' d' : G → B', Continuous a' ∧ Continuous b' ∧
      Continuous c' ∧ Continuous d' ∧ ∀ g, T' g = bor (p (α g)) (p (β g)) (p (u g)) (a' g) (b' g) (c' g) (d' g) := by
    have c1 : Continuous fun g => p (α g⁻¹) := hpc.comp (hα.comp continuous_inv)
    have c2 : Continuous fun g => p (β g⁻¹) := hpc.comp (hβ.comp continuous_inv)
    have c3 : Continuous fun g => p (u g⁻¹) := hpc.comp (hu.comp continuous_inv)
    refine ⟨_, _, _, _, (hT 0 1).mul ((c1.mul c2).mul c3), (hT 1 2).mul (c1.mul c3), (hT 0 2).mul (c1.mul c3),
      (hT 0 3).mul c3, fun g => ?_⟩
    obtain ⟨ν, hν⟩ := hG g
    exact bor_of (hi α g) (hi β g) (hi u g) (T' g) (hl g) (by simpa using hd g 0) (by simpa using hd g 1)
      (by simpa using hd g 2) (by simpa using hd g 3) hν
  have key := fun g h => by
    have e := (hT' (g * h)).symm
    rw [map_mul T', hT' g, hT' h, bor_mul, ← map_mul p, ← map_mul p, ← map_mul p, ← map_mul α, ← map_mul β,
      ← map_mul u] at e
    exact bor_inj (hun α (g * h)) (hun β (g * h)) (hun u (g * h)) e
  obtain ⟨a, ha, ea, pa⟩ := cocLift hP φ hφ p hp α hα (h0 _ (by simp)) (fun _ _ => 0) continuous_const (by simp)
    a' ha' fun g h => by rw [(key g h).1, map_zero, add_zero]
  obtain ⟨b, hb, eb, pb⟩ := cocLift hP φ hφ p hp β hβ (h0 _ (by simp)) (fun _ _ => 0) continuous_const (by simp)
    b' hb' fun g h => by rw [(key g h).2.1, map_zero, add_zero]
  obtain ⟨c, hc, ec, pc⟩ := cocLift hP φ hφ p hp (α * β) (hα.mul hβ) (h0 _ (by simp)) (fun g h => a g * β g * b h)
    (by fun_prop) (fun g h k => by simp only [ea, eb, map_mul, MonoidHom.mul_apply]; ring)
    c' hc' fun g h => by simp only [(key g h).2.2.1, map_mul, MonoidHom.mul_apply, pa, pb]
  obtain ⟨d, hd, ed, pd⟩ := cocLift hP φ hφ p hp (α * α * β) ((hα.mul hα).mul hβ) (h0 _ (by simp))
    (fun g h => a g * α g * β g * (c h - a h * b h) - c g * α g * a h)
    (by fun_prop) (fun g h k => by simp only [ea, eb, ec, map_mul, MonoidHom.mul_apply]; ring)
    d' hd' fun g h => by simp only [(key g h).2.2.2, map_mul, map_sub, MonoidHom.mul_apply, pa, pb, pc]
  have a1 : a 1 = 0 := by simpa using ea 1 1
  have b1 : b 1 = 0 := by simpa using eb 1 1
  have c1 : c 1 = 0 := by simpa [a1] using ec 1 1
  have d1 : d 1 = 0 := by simpa [a1, c1] using ed 1 1
  refine ⟨{ toFun := fun g => bor (α g) (β g) (u g) (a g) (b g) (c g) (d g)
            map_one' := by rw [a1, b1, c1, d1, map_one, map_one, map_one, bor_one]
            map_mul' := fun g h => by
              simp only [bor_mul, ea, eb, ec, ed, map_mul, MonoidHom.mul_apply, add_zero] },
    bor_cont hα hβ hu ha hb hc hd, fun g i j h => ?_, fun g i => ?_, fun g => bor_gsp _ _ _ _ _ _ _, fun g => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · fin_cases i <;> rfl
  · rw [hT', ← pa, ← pb, ← pc, ← pd]
    exact bor_map (p : B →+* B') _ _ _ _ _ _ _
end UpperTheory.V.Loc
