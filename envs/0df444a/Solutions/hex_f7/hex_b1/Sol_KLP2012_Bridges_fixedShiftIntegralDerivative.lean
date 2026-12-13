-- Prove2me | solution 1 for KLP2012.Bridges.fixedShiftIntegralDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:13:20.651996+00:00
-- url     : https://prove2.me/submissions/a63cb6b6-5763-47c9-805a-116f280e208d

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (f w : ℝ → ℝ) (hfM : Measurable f) (hw : Measurable w)
    (hC : ContDiffOn ℝ 1 f (Ioi (0:ℝ))) (b : ℝ)
    (hi : IntegrableOn w (Ioo (0:ℝ) b))
    (x : ℝ) (hx : b<x) (hb : 0≤b) :
    HasDerivAt (fun t=>∫ y in Ioo (0:ℝ) b,w y*f (t-y))
      (∫ y in Ioo (0:ℝ) b,w y*deriv f (x-y)) x := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 b)
  let a := (b+x)/2
  have ha : b<a := by dsimp [a]; linarith
  have hax : a<x := by dsimp [a]; linarith
  have heq (t y : ℝ) (ht : t∈Ioo a (x+1)) (hy : y∈Ioo 0 b) :
      t-y ∈ Icc (a-b) (x+1) := by
    refine ⟨?_,?_⟩ <;> linarith [ht.1,ht.2,hy.1,hy.2]
  have hsub : Icc (a-b) (x+1) ⊆ Ioi (0:ℝ) :=
    fun _ ht=> (sub_pos.mpr ha).trans_le ht.1
  have hD := (hC.deriv_of_isOpen (m:=0) isOpen_Ioi (by decide)).continuousOn
  obtain ⟨C,hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hC.continuousOn.mono hsub)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hD.mono hsub)
  let F (t y : ℝ) := w y*f (t-y)
  let D (t y : ℝ) := w y*deriv f (t-y)
  let M (y : ℝ) := ‖w y‖*K
  have hM : Integrable M μ := hi.norm.mul_const K
  have hxS : x ∈ Ioo a (x+1) := ⟨hax,lt_add_one _⟩
  have hFi : Integrable (F x) μ := by
    unfold F
    apply hi.mul_bdd (c:=C) ((hfM.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy
    exact hC' _ (heq x y hxS hy)
  have hFm : ∀ t : ℝ,AEStronglyMeasurable (F t) μ := by
    intro t; exact (hw.mul (hfM.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (D x) μ := by
    have hd : Measurable (deriv f) := measurable_deriv f
    exact (hw.mul (hd.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hB : ∀ᵐ y ∂μ, ∀ t∈Ioo a (x+1), ‖D t y‖ ≤ M y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy t ht
    dsimp only [D,M]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK _ (heq t y ht hy)) (norm_nonneg _)
  have hd : ∀ᵐ y ∂μ,∀ t∈Ioo a (x+1),HasDerivAt (F · y) (D t y) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy t ht
    have hm : 0<t-y := hsub (heq t y ht hy)
    have H := (hC.differentiableOn one_ne_zero (t-y) hm).differentiableAt (Ioi_mem_nhds hm)
    simpa only [F,D,Function.comp_def,id_eq,mul_one] using
      (H.hasDerivAt.comp t ((hasDerivAt_id t).sub_const y)).const_mul (w y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hxS.1 hxS.2)
    (Eventually.of_forall hFm) hFi hDm hB hM hd).2
