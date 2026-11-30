-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_res_isPotential_24ccbbf0e1d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:04.413132+00:00
-- url     : https://prove2.me/submissions/824102e7-fb66-4179-99e1-3f6c45768488

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_00.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_UnitChartOperator
import Theorems.hex_64.hex_09.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_holo_e570b372581a
import Theorems.hex_f0.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_mem_4c5488d76894
import Theorems.hex_34.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_compat_c1fc93db7599
import Theorems.hex_02.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_contDiffOn_comp_dcd50d5cca1a
import Theorems.hex_31.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_continuousOn_lift_e6623d19a860
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (GroundTheory.Heights₂.Heights.NumbersDVR.MRing ι ℂ)} {e : ℕ}
namespace GroundTheory.Heights₂.Heights.Inter
theorem _root_.solution (R : Res ι P e) {L : HLine ι} (hL : IsSmoothMetric P L) :
    IsPotential R.atlas (R.pot (logH L)) := by
  classical
  refine ⟨fun x j => res_contDiffOn_comp R hL x j, fun x x' y hy => ?_⟩
  have hy' : y ∈ R.R.src (R.idx x) ∩ R.R.src (R.idx x') := hy
  choose p hp using (res_mem R x' hy'.2).1
  obtain ⟨c, hc, hcy⟩ := res_compat R x x' hy'.1 hy'.2
  have hnum : ∀ k, R.liftAt x y ⟨k, p k⟩ ≠ 0 := fun k => by
    rw [hcy]; exact mul_ne_zero (hc k) (hp k)
  have hr : ∀ k, R.liftAt x y ⟨k, p k⟩ / R.liftAt x' y ⟨k, p k⟩ ≠ 0 :=
    fun k => div_ne_zero (hnum k) (hp k)
  have hO : IsOpen (R.R.src (R.idx x) ∩ R.R.src (R.idx x')) :=
    (R.R.isOpen_alt_bis _).inter (R.R.isOpen_alt_bis _)

  let q : K → R.R.M → ℂ := fun k z => R.liftAt x z ⟨k, p k⟩ / R.liftAt x' z ⟨k, p k⟩ /
    (R.liftAt x y ⟨k, p k⟩ / R.liftAt x' y ⟨k, p k⟩)
  let W : Set R.R.M := {z | z ∈ R.R.src (R.idx x) ∩ R.R.src (R.idx x') ∧
    ∀ k, R.liftAt x' z ⟨k, p k⟩ ≠ 0 ∧ q k z ∈ Complex.slitPlane}
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have hn : ∀ k, ContinuousAt (fun z => R.liftAt x z ⟨k, p k⟩) z := fun k =>
      ((res_continuousOn_lift R x _).mono Set.inter_subset_left).continuousAt (hO.mem_nhds hz.1)
    have hd : ∀ k, ContinuousAt (fun z => R.liftAt x' z ⟨k, p k⟩) z := fun k =>
      ((res_continuousOn_lift R x' _).mono Set.inter_subset_right).continuousAt (hO.mem_nhds hz.1)
    filter_upwards [hO.mem_nhds hz.1, eventually_all.mpr fun k => (hd k).eventually_ne (hz.2 k).1,
      eventually_all.mpr fun k => (((hn k).div (hd k) (hz.2 k).1).div_const _).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (hz.2 k).2)] with w h1 h2 h3
    exact ⟨h1, fun k => ⟨h2 k, h3 k⟩⟩
  have hyW : y ∈ W := by
    refine ⟨hy', fun k => ⟨hp k, ?_⟩⟩
    have : q k y = 1 := div_self (hr k)
    rw [this]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  let G : R.R.M → ℂ := fun z => ∑ k, ((L.a k : ℝ) : ℂ) *
    (Complex.log (q k z) + ((Real.log ‖R.liftAt x y ⟨k, p k⟩ / R.liftAt x' y ⟨k, p k⟩‖ : ℝ) : ℂ))
  refine ⟨W, hW, hyW, G, fun j y' hy'' => ?_, fun z hz => ?_⟩
  ·
    have hz : (R.atlas.chart j).symm y' ∈ W := hy''.2
    have hterm : ∀ k, AnalyticAt ℂ (fun y'' => ((L.a k : ℝ) : ℂ) *
        (Complex.log (q k ((R.atlas.chart j).symm y'')) +
          ((Real.log ‖R.liftAt x y ⟨k, p k⟩ / R.liftAt x' y ⟨k, p k⟩‖ : ℝ) : ℂ))) y' := by
      intro k
      have hn : AnalyticAt ℂ (fun y'' => R.liftAt x ((R.atlas.chart j).symm y'') ⟨k, p k⟩) y' :=
        res_holo R x _ j y' ⟨hy''.1, hz.1.1⟩
      have hd : AnalyticAt ℂ (fun y'' => R.liftAt x' ((R.atlas.chart j).symm y'') ⟨k, p k⟩) y' :=
        res_holo R x' _ j y' ⟨hy''.1, hz.1.2⟩
      have hq : AnalyticAt ℂ (fun y'' => q k ((R.atlas.chart j).symm y'')) y' :=
        (hn.div hd (hz.2 k).1).div analyticAt_const (hr k)
      have hl : AnalyticAt ℂ (Complex.log ∘ fun y'' => q k ((R.atlas.chart j).symm y'')) y' :=
        AnalyticAt.comp (f := fun y'' => q k ((R.atlas.chart j).symm y''))
          (analyticAt_clog (hz.2 k).2) hq
      exact analyticAt_const.mul (hl.add analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun k _ => hterm k
  ·
    have hzW : z ∈ W := hz.1.1
    obtain ⟨c', hc', hcz⟩ := res_compat R x x' hzW.1.1 hzW.1.2
    have hpos : 0 < L.h (R.liftAt x' z) := L.pos _ (res_mem R x' hzW.1.2).1
    have hprod : (∏ k, ‖c' k‖ ^ L.a k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.mpr (hc' k))
    have hterm : ∀ k, Real.log ‖q k z‖ +
        Real.log ‖R.liftAt x y ⟨k, p k⟩ / R.liftAt x' y ⟨k, p k⟩‖ = Real.log ‖c' k‖ := by
      intro k
      have hqz : q k z = c' k / (R.liftAt x y ⟨k, p k⟩ / R.liftAt x' y ⟨k, p k⟩) := by
        simp only [q]
        rw [hcz, mul_div_assoc, div_self (hzW.2 k).1, mul_one]
      rw [hqz, norm_div, Real.log_div (norm_ne_zero_iff.mpr (hc' k))
        (norm_ne_zero_iff.mpr (hr k))]
      ring
    show Real.log (L.h (R.liftAt x z)) - Real.log (L.h (R.liftAt x' z)) = (G z).re
    rw [hcz, L.smul c' _ hc', Real.log_mul hprod hpos.ne', add_sub_cancel_right,
      Real.log_prod fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.mpr (hc' k))]
    simp only [G, Complex.re_sum, Complex.re_ofReal_mul, Complex.add_re, Complex.log_re,
      Complex.ofReal_re]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hterm k, Real.log_zpow]
end GroundTheory.Heights₂.Heights.Inter
