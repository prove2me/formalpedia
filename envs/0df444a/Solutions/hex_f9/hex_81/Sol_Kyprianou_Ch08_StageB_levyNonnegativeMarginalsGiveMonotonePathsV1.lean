-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.levyNonnegativeMarginalsGiveMonotonePathsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:57:07.814538+00:00
-- url     : https://prove2.me/submissions/c61454e5-319f-43ec-95c8-e5488bba2c2b

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hnonneg : ∀ t, ∀ᵐ ω ∂P, 0 ≤ X t ω) :
    ∀ᵐ ω ∂P, Monotone (fun t => X t ω) := by
  let d (r : ℚ) : ℝ≥0 := (r : ℝ).toNNReal
  have hd : DenseRange d := by
    have he : Function.Surjective Real.toNNReal := fun x => ⟨(x : ℝ), Real.toNNReal_coe⟩
    exact he.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
  have hp (s t : ℝ≥0) (hst : s ≤ t) : ∀ᵐ ω ∂P, X s ω ≤ X t ω := by
    have h := hX.stationary_increments s (t-s)
    have he : s + (t-s) = t := add_tsub_cancel_of_le hst
    rw [he] at h
    have ha : ∀ᵐ ω ∂P, 0 ≤ increment X 0 (t-s) ω := by
      simpa [increment,hX.start_zero] using hnonneg (t-s)
    have ht := h.symm.ae_snd (p := fun z : ℝ => 0 ≤ z) measurableSet_Ici ha
    exact ht.mono (fun ω hw => sub_nonneg.mp hw)
  have hq (i j : ℚ) : ∀ᵐ ω ∂P, d i ≤ d j → X (d i) ω ≤ X (d j) ω := by
    by_cases hh : d i ≤ d j
    · exact (hp _ _ hh).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hh h).elim)
  have hq' : ∀ᵐ ω ∂P, ∀ i j : ℚ, d i ≤ d j → X (d i) ω ≤ X (d j) ω :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hq i))
  filter_upwards [hq',hX.cadlag_ae] with ω hω hc
  intro s t hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  by_contra! hbad
  obtain ⟨y,hty,hys⟩ := exists_between hbad
  have hsN : {r : ℝ≥0 | y < X r ω} ∈ 𝓝[>] s :=
    (((hc s).1).mono Ioi_subset_Ici_self).tendsto (Ioi_mem_nhds hys)
  have htN : {r : ℝ≥0 | X r ω < y} ∈ 𝓝[>] t :=
    (((hc t).1).mono Ioi_subset_Ici_self).tendsto (Iio_mem_nhds hty)
  obtain ⟨u,hu,hu'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hst).1 hsN
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htN
  obtain ⟨i,hi⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hu.1)
  obtain ⟨j,hj⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hv)
  have hij : d i ≤ d j := hi.2.le.trans (hu.2.trans hj.1.le)
  exact (not_lt_of_ge (hω i j hij)) (lt_trans (hv' hj) (hu' hi))
