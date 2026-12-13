-- Prove2me | solution 1 for RefractedLevy2010.Bridges.farUpperConvolutionBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:00:01.336816+00:00
-- url     : https://prove2.me/submissions/9550cf5d-0131-4bb6-8caa-292d7acb771d

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (V g : ℝ → ℝ) (r b a : ℝ) (hba : b ≤ a) (hb : 0 ≤ b)
    (hVm : Measurable V) (hgm : Measurable g)
    (hVn : ∀ x, 0 ≤ V x) (ha : 0 < V a)
    (hgn : ∀ x ≥ b, 0 ≤ g x)
    (hB : ∀ z : ℝ, 0 ≤ z → V (a-z)/V a ≤ Real.exp (-r*z))
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*g z) (Ioi b)) :
    (∫ z in b..a,V (a-z)*g z)/V a ≤ ∫ z in Ioi b,Real.exp (-r*z)*g z := by
  let G (z : ℝ) := Real.exp (-r*z)*g z
  let F (z : ℝ) := V (a-z)/V a*g z
  have hF (z : ℝ) (hz : b ≤ z) : 0 ≤ F z ∧ F z ≤ G z :=
    ⟨mul_nonneg (div_nonneg (hVn _) ha.le) (hgn z hz),
      mul_le_mul_of_nonneg_right (hB z (hb.trans hz)) (hgn z hz)⟩
  have hGi : IntegrableOn G (Ioc b a) := hI.mono_set Ioc_subset_Ioi_self
  have hFi : IntegrableOn F (Ioc b a) := hGi.mono'
    ((((hVm.comp (measurable_const.sub measurable_id)).div_const _).mul hgm).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
      simpa only [Real.norm_eq_abs,abs_of_nonneg ((hF z hz.1.le).1)] using (hF z hz.1.le).2)
  have hE : (∫ z in b..a,V (a-z)*g z)/V a = ∫ z in Ioc b a,F z := by
    rw [intervalIntegral.integral_of_le hba,← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by dsimp [F]; ring
  rw [hE]
  exact (integral_mono_ae hFi hGi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
    exact (hF z hz.1.le).2)).trans (setIntegral_mono_set hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with z hz
    exact mul_nonneg (Real.exp_pos _).le (hgn z hz.le))
    (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc b a ⊆ Ioi b)))
