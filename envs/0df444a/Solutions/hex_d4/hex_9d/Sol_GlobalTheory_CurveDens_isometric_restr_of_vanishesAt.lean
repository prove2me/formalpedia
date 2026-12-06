-- Prove2me | solution 1 for GlobalTheory.CurveDens.isometric_restr_of_vanishesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:26:59.935759+00:00
-- url     : https://prove2.me/submissions/4accb9b8-6cd9-4328-aea0-3cd50acb6e2d

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricRestrictionVanishingLocus
import Theorems.hex_0c.hex_f5.Thm_GlobalTheory_CurveDens_exists_unit
import Theorems.hex_17.hex_60.Thm_GlobalTheory_CurveDens_unit_cocycle
import Theorems.hex_27.hex_03.Thm_GlobalTheory_CurveDens_detWeight_restrict
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_CurveDens_form_re_pos
import Theorems.hex_74.hex_fb.Thm_GlobalTheory_CurveDens_form_of_coef
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_00.hex_e0.Thm_GlobalTheory_CurveDens_IsDens_sub
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_70.hex_56.Thm_GlobalTheory_Met_form_resM
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_9b.hex_6d.Thm_GlobalTheory_VBExt_exists_adaptedChart
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens
variable {X Z : Scheme.{0}}
namespace GlobalTheory.CurveDens
theorem _root_.solution :
    ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (V L Q L' : X.Modules) (l : L ⟶ V) (m : V ⟶ Q)
      (w : l ≫ m = 0) (l' : L' ⟶ V), (ShortComplex.mk l m w).ShortExact → IsVB Q 1 →
      ∀ (hL : IsVB L 1) (hL' : IsVB L' 1) (hl : IsSubbundle l) (hl' : IsSubbundle l')
        (h : VMetric p V (1 + 1)) (H : h.IsCInf) (Z : Scheme.{0}) [IsIntegral Z] (i : Z ⟶ X),
        VanishesAt (l' ≫ m) (i (genericPoint Z)) →
          ((VMetric.det (H.restrict hl hL)).restr i).Isometric
            ((VMetric.det (H.restrict hl' hL')).restr i) := by
  intro k _ X p V L Q L' l m w l' hS hQ hL hL' hl hl' h H Z _ i hv
  refine HermLB.Isometric.symm ?_
  choose u α β hu hβ e using
    fun j : VBExt.AdaptedChart (ShortComplex.mk l m w) 1 1 × Chart L' 1 => exists_unit hS hL' hl' i hv j.1 j.2
  refine HermLB.isometric_of_local
    (J := VBExt.AdaptedChart (ShortComplex.mk l m w) 1 1 × Chart L' 1) (fun j => i ⁻¹ᵁ (j.1.U ⊓ j.2.U)) (fun z => ?_) (fun j _ => j.1.sub)
    (fun j _ => j.2) (fun j _ hz => mem_pull.2 hz.1) (fun j _ hz => mem_pull.2 hz.2) u
    (fun z j j' hz hz' => ?_) fun σ j y hy => ?_
  · obtain ⟨a, ha⟩ := VBExt.exists_adaptedChart hS hL hQ (i z)
    obtain ⟨U, t, hz, ht⟩ := hL' (i z)
    exact ⟨(a, ⟨U, t, ht⟩), ha, hz⟩
  · refine Eq.trans ?_ (congrArg (· * _) (congrArg₂ (fun a b => a * b⁻¹)
      (gm_pull_g (det L 1) i (𝟙 Z) z (fun _ => j.1.sub) (fun _ => j'.1.sub)
        (mem_pull.2 hz.1) (mem_pull.2 hz'.1))
      (gm_pull_g (det L' 1) i (𝟙 Z) z (fun _ => j.2) (fun _ => j'.2)
        (mem_pull.2 hz.2) (mem_pull.2 hz'.2)))).symm
    exact unit_cocycle hS i (hu j) (hu j') (hβ j') (e j) (e j') z hz hz'
  · have hx : Points.PtsOver.map i rfl _ y ∈ ptsIn p σ (j.1.U ⊓ j.2.U) := hy
    have hx₁ := (mem_ptsIn_inf.1 hx).1
    have hx₂ := (mem_ptsIn_inf.1 hx).2
    have hb : ev p σ _ (β j) (Points.PtsOver.map i rfl _ y) = 0 := by
      rw [← ev_app i rfl, hβ, ev_eq hy, map_zero]
    have ha : ev (i ≫ p) σ _ (u j).val y = ev p σ _ (α j) (Points.PtsOver.map i rfl _ y) := by
      rw [hu, ev_app i rfl]
    have hα := ev_ne_zero hy (u j).isUnit
    have hf := form_of_coef (h.met σ) (e j) hb
    rw [app_resM, (h.met σ).form_resM _ _ _ hx, (h.met σ).form_resM _ _ _ hx, ← ha] at hf
    have hp := form_re_pos (h.met σ) hl hL j.1.sub hx₁
    have E₁ := (Weight.pull_φ ((h.met σ).restrict hl hL).detWeight i rfl (fun _ => j.1.sub) y).trans
      (detWeight_restrict (h.met σ) hl hL j.1.sub _)
    have E₂ := (Weight.pull_φ ((h.met σ).restrict hl' hL').detWeight i rfl (fun _ => j.2) y).trans
      (detWeight_restrict (h.met σ) hl' hL' j.2 _)
    refine E₁.trans (Eq.trans ?_ (congrArg (· + _) E₂).symm)
    rw [hf, Complex.re_ofReal_mul, Real.log_mul (by positivity) (by exact hp.ne'), logSq]
    exact (show ∀ a b : ℝ, -b = -(a + b) + a from fun a b => by ring) _ _
end GlobalTheory.CurveDens
