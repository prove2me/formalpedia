-- Prove2me | solution 1 for DecompCommonAgency.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:14.043463+00:00
-- url     : https://prove2.me/submissions/25e72edf-cd9f-4846-bcb7-816ffa20407b

import Mathlib
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

private theorem sides {g : ℝ → ℝ} {d t : ℝ} : HasDerivAt g d t ↔
    HasRightDerivAt g d t ∧ HasLeftDerivAt g d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  have hr : HasRightDerivAt g d t ↔ Tendsto (fun h : ℝ => h⁻¹ • (g (t + h) - g t))
      (𝓝[>] 0) (𝓝 d) := by simp [HasRightDerivAt, div_eq_mul_inv, mul_comm]
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h.neg
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_lt_zero.mpr (show 0 < h from hh)
  have hpos : Tendsto (fun h : ℝ => -h) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun h : ℝ => h) (𝓝[<] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h.neg
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_pos.mpr (show h < 0 from hh)
  rw [hr, and_comm]
  apply and_congr_right
  intro _
  constructor
  · intro h
    unfold HasLeftDerivAt
    convert! h.comp hneg using 1
    ext x
    simp only [Function.comp_apply, smul_eq_mul, sub_eq_add_neg, inv_neg, div_eq_mul_inv]
    ring
  · intro h
    unfold HasLeftDerivAt at h
    convert! h.comp hpos using 1
    ext x
    simp only [Function.comp_apply, smul_eq_mul, sub_eq_add_neg, inv_neg, div_eq_mul_inv, neg_neg]
    ring

private theorem contact {a b t : ℝ} {f V : ℝ → ℝ} {p q r s : ℝ}
    (ht : t ∈ Ioo a b) (he : V t = f t) (hle : ∀ x ∈ Icc a b, f x ≤ V x)
    (fp : HasRightDerivAt f p t) (fq : HasLeftDerivAt f q t)
    (vr : HasRightDerivAt V r t) (vs : HasLeftDerivAt V s t) : p ≤ r ∧ s ≤ q := by
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add h0
  have hq : Tendsto (fun h : ℝ => t - h) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub h0
  have hm := Icc_mem_nhds ht.1 ht.2
  constructor
  · apply le_of_tendsto_of_tendsto fp vr
    filter_upwards [self_mem_nhdsWithin, hp.eventually hm] with h hh hx
    rw [he]
    exact div_le_div_of_nonneg_right (sub_le_sub (hle _ hx) le_rfl) (le_of_lt hh)
  · apply le_of_tendsto_of_tendsto vs fq
    filter_upwards [self_mem_nhdsWithin, hq.eventually hm] with h hh hx
    rw [he]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hle _ hx) _) (le_of_lt hh)

private theorem sideMax {J : Type uJ} [Finite J] {a b x : ℝ} {f : J → ℝ → ℝ} {g : ℝ → ℝ}
    (hx : x ∈ Ioo a b) (hc : ∀ j, ContinuousAt (f j) x)
    (hg : IsPointwiseMax f g a b) (s : ℝ → ℝ) (D : J → ℝ)
    (hs : Tendsto s (𝓝[>] 0) (𝓝 x))
    (hD : ∀ j, Tendsto (fun h => (f j (s h) - f j x) / h) (𝓝[>] 0) (𝓝 (D j))) :
    ∃ v, Tendsto (fun h => (g (s h) - g x) / h) (𝓝[>] 0) (𝓝 v) := by
  classical
  letI := Fintype.ofFinite J
  let A := Finset.univ.filter (fun j => g x = f j x)
  obtain ⟨j₀, h₀, hbound⟩ := hg x (Ioo_subset_Icc_self hx)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image A D
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  have he : g x = f j x := (Finset.mem_filter.mp hj).2
  have hin : ∀ᶠ h in 𝓝[>] (0 : ℝ), s h ∈ Icc a b := hs (Icc_mem_nhds hx.1 hx.2)
  refine ⟨D j, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro u hu
    filter_upwards [hin, self_mem_nhdsWithin, (hD j).eventually (Ioi_mem_nhds hu)] with h hh hp hd
    obtain ⟨_, _, hb⟩ := hg _ hh
    rw [he]
    exact lt_of_lt_of_le hd (div_le_div_of_nonneg_right (sub_le_sub (hb j) le_rfl) (le_of_lt hp))
  · intro u hu
    have all : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ k, g (s h) = f k (s h) →
        (g (s h) - g x) / h < u := by
      apply eventually_all.2
      intro k
      by_cases hk : g x = f k x
      · have hd : D k < u := (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)).trans_lt hu
        filter_upwards [(hD k).eventually (Iio_mem_nhds hd)] with h hh hm
        rw [hm, hk]
        exact hh
      · have hl : f k x < f j x := he ▸ lt_of_le_of_ne (hbound k) (Ne.symm hk)
        have hv := ((hc k).tendsto.comp hs).eventually_lt ((hc j).tendsto.comp hs) hl
        filter_upwards [hin, hv] with h hh hv' hm
        obtain ⟨_, _, hb⟩ := hg _ hh
        exact (hv'.not_ge ((hb j).trans_eq hm)).elim
    filter_upwards [all, hin] with h ha hh
    obtain ⟨k, hk, _⟩ := hg _ hh
    exact ha k hk

theorem solution :
    (∀ {J : Type uJ} [Finite J] [Nonempty J] (a b : ℝ)
        (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → (∀ j, ContDiffOn ℝ 1 (f j) (Icc a b)) →
      IsPointwiseMax f g a b →
      ∀ x ∈ Ioo a b, ∃ dplus dminus,
        HasRightDerivAt g dplus x ∧ HasLeftDerivAt g dminus x ∧ dminus ≤ dplus) ∧
    (∀ {J : Type uJ} [Nonempty J] (a b : ℝ)
        (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → (∀ j, ContDiffOn ℝ 1 (f j) (Icc a b)) →
      IsPointwiseMax f g a b →
      (∀ x ∈ Ioo a b, ∃ dplus dminus,
        HasRightDerivAt g dplus x ∧ HasLeftDerivAt g dminus x) →
      ∀ x ∈ Ioo a b, ∀ dplus dminus,
        HasRightDerivAt g dplus x → HasLeftDerivAt g dminus x → dminus ≤ dplus) := by
  have cmp {J : Type uJ} {a b : ℝ} {f : J → ℝ → ℝ} {g : ℝ → ℝ}
      (hf : ∀ j, ContDiffOn ℝ 1 (f j) (Icc a b)) (hg : IsPointwiseMax f g a b)
      {x : ℝ} (hx : x ∈ Ioo a b) {p q : ℝ} (hp : HasRightDerivAt g p x)
      (hq : HasLeftDerivAt g q x) : q ≤ p := by
    obtain ⟨j, he, _⟩ := hg x (Ioo_subset_Icc_self hx)
    have hd := (hf j).differentiableOn one_ne_zero |>.differentiableAt (Icc_mem_nhds hx.1 hx.2)
    obtain ⟨r, l⟩ := sides.mp hd.hasDerivAt
    have ub (t : ℝ) (ht : t ∈ Icc a b) : f j t ≤ g t := by
      obtain ⟨_, _, h⟩ := hg _ ht
      exact h j
    exact (contact hx he ub r l hp hq).2.trans (contact hx he ub r l hp hq).1
  constructor
  · intro J hfin hn a b f g hab hf hg x hx
    have hd (j : J) : DifferentiableAt ℝ (f j) x :=
      ((hf j).differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hx.1 hx.2)
    have hc := fun j => (hd j).continuousAt
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    obtain ⟨p, hp⟩ := sideMax hx hc hg (fun h => x + h) (fun j => deriv (f j) x)
      (by simpa using (tendsto_const_nhds (x := x)).add h0)
      (fun j => (sides.mp (hd j).hasDerivAt).1)
    have hm (j : J) : Tendsto (fun h => (f j (x - h) - f j x) / h) (𝓝[>] 0)
        (𝓝 (-deriv (f j) x)) := by
      have ht := (sides.mp (hd j).hasDerivAt).2
      unfold HasLeftDerivAt at ht
      simpa only [← neg_div, neg_sub] using ht.neg
    obtain ⟨q, hq⟩ := sideMax hx hc hg (fun h => x - h) (fun j => -deriv (f j) x)
      (by simpa using (tendsto_const_nhds (x := x)).sub h0) hm
    have hq' : HasLeftDerivAt g (-q) x := by
      unfold HasLeftDerivAt
      simpa only [← neg_div, neg_sub] using hq.neg
    exact ⟨p, -q, hp, hq', cmp hf hg hx hp hq'⟩
  · intro J hn a b f g hab hf hg _ x hx p q hp hq
    exact cmp hf hg hx hp hq
