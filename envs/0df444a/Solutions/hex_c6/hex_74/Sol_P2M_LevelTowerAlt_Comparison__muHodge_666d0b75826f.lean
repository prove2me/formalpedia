-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__muHodge_666d0b75826f
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:08:18.651028+00:00
-- url     : https://prove2.me/submissions/7829e2a1-a90c-4c62-b348-4476161a2675

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBound
import Definitions.hex_93.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeDegree
import Definitions.hex_15.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorWedgeDetChangeStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_b2.hex_4d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MhChange
import Theorems.hex_0b.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhMuFree_det_re_pos
import Theorems.hex_bb.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhMuFree_exists_smallPart
import Theorems.hex_d9.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhMuFree_frames
import Theorems.hex_1a.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhMuFree_norm_eq
import Theorems.hex_40.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhMuFree_phMu_eq
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_not
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_complex_points_iff_centres
import Theorems.hex_c0.hex_b9.Thm_GlobalTheory_T_component_data_hodge_first
import Theorems.hex_a1.hex_82.Thm_GlobalTheory_T_unit_value_frame_domain
import Theorems.hex_05.hex_8b.Thm_GlobalTheory_T_valAt_iff_value_at
import Theorems.hex_74.hex_11.Thm_GlobalTheory_T_vertical_hodge_metric_log_formula
import Theorems.hex_4f.hex_be.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_exists_value_0bcb694f462f
import Theorems.hex_20.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mem_mCoordIdeal_iff_of_homog_49b53f892bb1
import Theorems.hex_61.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_proof_98f7e1cbdfbe
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6
import Theorems.hex_fd.hex_be.Thm_P2M_LevelTowerAlt_Comparison__mh_change_da1d4305cc83
import Theorems.hex_64.hex_ff.Thm_P2M_LevelTowerAlt_Comparison__mh_char0_f2181c6b1778
import Theorems.hex_be.hex_74.Thm_P2M_LevelTowerAlt_Comparison__mh_chg_aecca4a80fe7
import Theorems.hex_15.hex_b7.Thm_P2M_LevelTowerAlt_Comparison__mh_inv_2a7a4155e823
import Theorems.hex_39.hex_ee.Thm_P2M_LevelTowerAlt_Comparison__mh_mul_2c6cdfb9a4aa
import Theorems.hex_12.hex_14.Thm_P2M_LevelTowerAlt_Comparison__mh_prod_a2704fae5d2b
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
theorem solution : MuHodge := by
  intro hG E _ _ _ _ H D Xo l c Y II K _ J _ Ω _ _ W _ _ Dc Hd S₀ Or B bb s lam hs hΛ z w hw hi
  have h : genPt Or.𝔐.ξ ⤳ centre z := Or.𝔐.all _
  have : CharZero Ω := algebraRat.charZero Ω
  have htie : CoordTie ℤ Or.𝔐.ξ (fun c' : (k : K) → J k => ∏ k, Dc.y ⟨k, c' k⟩) := Or.𝔐.tie
  have hS : ∀ p ∈ Dc.SB B, p ∈ Dc.S := fun p hp => (Finset.mem_filter.1 hp).1
  have hmc : w ∈ mcPts (mCoordIdeal Dc.y) := (GlobalTheory.T.complex_points_iff_centres Or.𝔐.X Ω Or.𝔐.ξ K J Dc.y htie w).2 ⟨z, h, hw⟩
  obtain ⟨d⟩ := GlobalTheory.T.component_data_hodge_first E H D l (Xo l) c Y II K J Ω W Dc Hd S₀ Or z w hw
  obtain ⟨s', hs'⟩ := PhMuFree.exists_smallPart Or d
  obtain ⟨Γ, hΓ, hpd, -⟩ := PhMuFree.norm_eq Or hw hi d hs'
  have hph := PhMuFree.phMu_eq Or hw hi d hs' hΓ
  obtain ⟨T, hT, hΩ⟩ := mh_change Or hs hΛ d hs'
  have hu := GlobalTheory.T.unit_value_frame_domain Or.𝔐.X Ω Or.𝔐.ξ K J Dc.y z w d.c d.f d.u htie h hw d.inDom d.unit
  have hy : ∀ k, Dc.y ⟨k, d.c k⟩ ≠ 0 := fun k => (hw.2 k _ (IsUnit.mk0 _ (d.inDom.1 k))).1
  have hm : chartMono Dc.y d.c Hd.aMu ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hy k)
  have n₀ : lam * ∏ τ, (T τ).det ≠ 0 := hΩ ▸ mul_ne_zero d.unit.1 hm
  have hlam : lam ≠ 0 := left_ne_zero_of_mul n₀
  have hd : ∀ τ, (T τ).det ≠ 0 := fun τ => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul n₀) τ (Finset.mem_univ τ)
  have hex : ∃ c : (k : K) → J k, ∀ k, w ⟨k, c k⟩ ≠ 0 := ⟨d.c, d.inDom.1⟩
  have hvert : ∀ p ∈ Dc.SB B, MvPolynomial.aeval Dc.y (Dc.vnum p) / MvPolynomial.aeval Dc.y (Dc.vden p) ≠ 0 ∧
      MhQ Or.𝔐.ξ Dc.y z w d.c (Dc.vdeg p)
        (MvPolynomial.aeval Dc.y (Dc.vnum p) / MvPolynomial.aeval Dc.y (Dc.vden p)) (Dc.vertFactor p w) := by
    intro p hp
    have hv := Dc.vertical p (hS p hp)
    obtain ⟨v, -, hv1⟩ := VertFactorPos.exists_value hmc (Dc.S_prime p (hS p hp)).ne_zero hv hex.choose hex.choose_spec
    refine ⟨?_, mh_chg h hw hex.choose_spec d.inDom.1 ⟨v, ?_, ?_⟩⟩
    · obtain ⟨bf, bg, hf, hg, -⟩ := hv.degrees
      exact div_ne_zero (fun h0 => hv.num_not_mem ((VertFactorPos.mem_mCoordIdeal_iff_of_homog _ hf).2 h0))
        fun h0 => hv.den_not_mem ((VertFactorPos.mem_mCoordIdeal_iff_of_homog _ hg).2 h0)
    · have h1 := (GlobalTheory.T.valAt_iff_value_at Or.𝔐.X Ω Or.𝔐.ξ K J Dc.y htie z w h hw _ _).2 hv1
      simp only [chartMono, Pi.neg_apply, _root_.zpow_neg, Finset.prod_inv_distrib] at h1
      rwa [← div_eq_mul_inv] at h1
    · rw [ComponentData.vertFactor, dif_pos hex, valAt_eq hmc hv1, zMono, norm_prod]
      simp only [norm_zpow]
  have hQ1 : MhQ Or.𝔐.ξ Dc.y z w d.c Hd.aMu (lam * ∏ τ, (T τ).det)
      (‖valAt Dc.y d.u w‖ * ∏ k, ‖w ⟨k, d.c k⟩‖ ^ Hd.aMu k) := by
    refine ⟨_, ?_, rfl⟩
    rw [← hΩ]
    show ValAt _ _ (d.u * chartMono Dc.y d.c Hd.aMu / chartMono Dc.y d.c Hd.aMu) _
    rw [mul_div_cancel_right₀ _ hm]
    exact hu.2
  have hQ := mh_mul hw d.inDom.1 hQ1 (mh_prod h hw d.inDom.1 (Dc.SB B) fun p hp => (hvert p hp).2)
  have hA : 0 < ‖valAt Dc.y d.u w‖ * ∏ k, ‖w ⟨k, d.c k⟩‖ ^ Hd.aMu k :=
    mul_pos (norm_pos_iff.2 hu.1) (Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.2 (d.inDom.1 k)) _)
  have hsq : ∀ τ, 0 < Real.sqrt (Γ τ).det.re := fun τ => Real.sqrt_pos.2 (PhMuFree.det_re_pos (hpd τ))
  have hsq' : 0 < ∏ τ, Real.sqrt (Γ τ).det.re := Finset.prod_pos fun τ _ => hsq τ
  have hvp : ∀ p ∈ Dc.SB B, 0 < Dc.vertFactor p w := fun p hp => VertFactorPos.proof II _ K J Ω W Dc p (hS p hp) w hmc
  have hvp' : 0 < ∏ p ∈ Dc.SB B, Dc.vertFactor p w := Finset.prod_pos hvp
  have hh : (muVert Hd B).h w = (‖valAt Dc.y d.u w‖ * ∏ k, ‖w ⟨k, d.c k⟩‖ ^ Hd.aMu k) *
      (∏ p ∈ Dc.SB B, Dc.vertFactor p w) * ∏ τ, Real.sqrt (Γ τ).det.re := by
    refine Real.log_injOn_pos ((muVert Hd B).pos w hmc.1) (mul_pos (mul_pos hA hvp') hsq') ?_
    rw [GlobalTheory.T.vertical_hodge_metric_log_formula K J II _ Ω W Dc Hd B w hmc, Real.log_mul (mul_pos hA hvp').ne' hsq'.ne', Real.log_mul hA.ne' hvp'.ne',
      Real.log_prod fun p hp => (hvp p hp).ne', Real.log_prod fun τ _ => (hsq τ).ne']
    have e : ∑ τ, Real.log (Real.sqrt (Γ τ).det.re) = (∑ τ, Real.log (Γ τ).det.re) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun τ _ => Real.log_sqrt (PhMuFree.det_re_pos (hpd τ)).le
    have e' : Real.log ((muLine Hd).h w) = phMu Hd w := rfl
    rw [e, e', hph]
    ring
  have hP : ∏ p ∈ Dc.SB B, MvPolynomial.aeval Dc.y (Dc.vnum p) / MvPolynomial.aeval Dc.y (Dc.vden p) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => (hvert p hp).1
  have hP' : ∏ p ∈ Dc.SB B, MvPolynomial.aeval Dc.y (Dc.vden p) / MvPolynomial.aeval Dc.y (Dc.vnum p) =
      (∏ p ∈ Dc.SB B, MvPolynomial.aeval Dc.y (Dc.vnum p) / MvPolynomial.aeval Dc.y (Dc.vden p))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (inv_div _ _).symm
  refine ⟨h, s', fun τ => (T τ)⁻¹, Γ, fun τ => ⟨?_, mh_inv (hT τ) (hd τ), hΓ τ, hpd τ⟩, ?_, hw, fun c' hc' => ?_⟩
  · have hf := (PhMuFree.frames Or hw d hs' τ h).2.1
    refine ⟨hf.1, Eq.trans ?_ hf.2⟩
    refine (Lat.patch_of_not _ _ _ fun p hp => mh_char0 h ?_).trans
      (Lat.patch_of_not _ _ _ fun p hp => mh_char0 h (Or.𝔐.S_prime p hp)).symm
    exact (Finset.mem_union.1 hp).elim (Or.𝔐.S_prime p) fun hp => Dc.S_prime p (hS p hp)
  · rw [hP']
    exact mul_ne_zero (inv_ne_zero hlam) (inv_ne_zero hP)
  · obtain ⟨u, hu1, hu2⟩ := mh_chg h hw d.inDom.1 hc' hQ
    refine ⟨u, ?_, ?_⟩
    · convert hu1 using 1
      have e : ∏ τ, ((T τ)⁻¹).det = (∏ τ, (T τ).det)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun τ _ => by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      rw [hP', e, inv_inv]
      show _ / ((∏ k, Dc.y ⟨k, c' k⟩ ^ (Hd.aMu + ∑ p ∈ Dc.SB B, Dc.vdeg p) k) * _) = _
      field_simp
    · rw [hh]
      refine Eq.trans ?_ hu2
      field_simp
