-- Prove2me | solution 1 for ShippingContracts.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:16:22.601029+00:00
-- url     : https://prove2.me/submissions/5ba979bc-3457-4b8f-aabb-d525ae7c0dd3

import Mathlib
import Definitions.hex_2a.hex_6d.Def_ShippingContracts_Model

open MeasureTheory ProbabilityTheory

namespace ShippingContracts.ThmFour

/-- The newsvendor cost `G(q) = E[c_o (q − D)⁺ + a (D − q)⁺]`. -/
noncomputable def nvCost (μ : Measure ℝ) (co a q : ℝ) : ℝ :=
  ∫ x, (co * max (q - x) 0 + a * max (x - q) 0) ∂μ

lemma nv_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a q : ℝ) :
    Integrable (fun x => co * max (q - x) 0 + a * max (x - q) 0) μ := by
  have h1 : Integrable (fun x : ℝ => q - x) μ := (integrable_const q).sub hint
  have h2 : Integrable (fun x : ℝ => x - q) μ := hint.sub (integrable_const q)
  exact (h1.pos_part.const_mul co).add (h2.pos_part.const_mul a)

lemma nv_pointwise (co a q y x : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) :
    (y - q) * ((co + a) * (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ≤
      (co * max (y - x) 0 + a * max (x - y) 0) - (co * max (q - x) 0 + a * max (x - q) 0) := by
  by_cases hx : x ≤ q
  · rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), max_eq_left (by linarith : (0:ℝ) ≤ q - x),
      max_eq_right (by linarith : x - q ≤ 0)]
    have h1 : y - x ≤ max (y - x) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (x - y) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 hco, mul_nonneg ha h2]
  · rw [not_le] at hx
    rw [Set.indicator_of_notMem (by simpa using hx), max_eq_right (by linarith : q - x ≤ 0),
      max_eq_left (by linarith : (0:ℝ) ≤ x - q)]
    have h1 : x - y ≤ max (x - y) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (y - x) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg hco h2]

/-- Subgradient inequality: `G(y) − G(q) ≥ (y − q)((c_o + a) F(q) − a)`. -/
lemma nv_subgrad (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) (q y : ℝ) :
    (y - q) * ((co + a) * cdf μ q - a) ≤ nvCost μ co a y - nvCost μ co a q := by
  unfold nvCost
  rw [← integral_sub (nv_integrable μ hint co a y) (nv_integrable μ hint co a q)]
  have hind : Integrable (fun x => (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a)) μ :=
    (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a)
      |>.sub (integrable_const a)).const_mul (y - q)
  have hcalc : ∫ x, (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ∂μ = (y - q) * ((co + a) * cdf μ q - a) := by
    rw [integral_const_mul, integral_sub
      (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a))
      (integrable_const a), integral_const_mul, integral_indicator_const _ measurableSet_Iic,
      integral_const, cdf_eq_real]
    simp
  rw [← hcalc]
  exact integral_mono hind ((nv_integrable μ hint co a y).sub (nv_integrable μ hint co a q))
    (fun x => nv_pointwise co a q y x hco ha)

lemma cdf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) : cdf μ 0 = 0 := by
  have hneg : ∀ x < (0:ℝ), cdf μ x = 0 := by
    intro x hx
    rw [cdf_eq_real]
    have h0 : μ {y : ℝ | ¬ 0 ≤ y} = 0 := ae_iff.1 hD.nonneg
    have : μ (Set.Iic x) = 0 :=
      measure_mono_null (fun y hy => by simp at hy ⊢; linarith) h0
    simp [Measure.real, this]
  have hcl : IsClosed {x : ℝ | cdf μ x = 0} := isClosed_eq hD.continuous_cdf continuous_const
  have hsub : closure (Set.Iio (0:ℝ)) ⊆ {x : ℝ | cdf μ x = 0} :=
    hcl.closure_subset_iff.2 (fun x hx => hneg x hx)
  rw [closure_Iio] at hsub
  exact hsub (Set.mem_Iic.2 le_rfl)

/-- Every `t ∈ [0, 1)` is `F(q)` for some `q ≥ 0`. -/
lemma exists_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : ∃ q : ℝ, 0 ≤ q ∧ cdf μ q = t := by
  obtain ⟨R, hR⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht1)).exists_forall_of_atTop
  set R' := max R 0
  have hR' : t < cdf μ R' := hR R' (le_max_left _ _)
  have hmem : t ∈ Set.Icc (cdf μ 0) (cdf μ R') := by
    rw [cdf_zero μ hD]; exact ⟨ht0, hR'.le⟩
  obtain ⟨q, hq, hqt⟩ := intermediate_value_Icc (le_max_right R 0)
    hD.continuous_cdf.continuousOn hmem
  exact ⟨q, hq.1, hqt⟩

/-- Newsvendor comparison: with `c_o > 0`, `a ≥ 0` and `F(q*) = a/(a + c_o)`, `q* ≥ 0`,
`q*` minimizes `G`, and strictly so against every `q ≥ 0` with `F(q) ≠ F(q*)`. -/
lemma nv_argmin (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (co a : ℝ) (hco : 0 < co) (ha : 0 ≤ a) (qs : ℝ) (hqs0 : 0 ≤ qs)
    (hqs : cdf μ qs = a / (a + co)) :
    (∀ y, nvCost μ co a qs ≤ nvCost μ co a y) ∧
    (∀ q, 0 ≤ q → cdf μ q ≠ a / (a + co) → nvCost μ co a qs < nvCost μ co a q) := by
  have hpos : 0 < a + co := by linarith
  have hh : (co + a) * cdf μ qs - a = 0 := by
    rw [hqs]; field_simp; ring
  have ht1 : a / (a + co) < 1 := by rw [div_lt_one hpos]; linarith
  have sg := nv_subgrad μ hD.integrable co a hco.le ha
  refine ⟨fun y => by have := sg qs y; rw [hh, mul_zero] at this; linarith, ?_⟩
  intro q hq0 hne
  set m := (q + qs) / 2
  have hm0 : 0 ≤ m := by positivity
  have h2 := sg qs m
  rw [hh, mul_zero] at h2
  have h3 := sg m q
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `F(q) < t`, so `q < q*` and `F(m) < t`
    have hqlt : q < qs := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ m < cdf μ qs := by
      have hle : cdf μ m ≤ cdf μ qs := monotone_cdf μ (by simp only [m]; linarith)
      exact hD.strictMonoOn_cdf ⟨hm0, by linarith⟩ ⟨hqs0, by linarith⟩
        (by simp only [m]; linarith)
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos_of_neg_of_neg
      · simp only [m]; linarith
      · have : (co + a) * cdf μ m < (co + a) * cdf μ qs :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith
  · have hqgt : qs < q := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ qs < cdf μ m := by
      by_cases h1 : cdf μ m < 1
      · exact hD.strictMonoOn_cdf ⟨hqs0, by linarith⟩ ⟨hm0, h1⟩ (by simp only [m]; linarith)
      · rw [not_lt] at h1; linarith
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos
      · simp only [m]; linarith
      · have : (co + a) * cdf μ qs < (co + a) * cdf μ m :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith

lemma pos_int (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (a : ℝ) :
    Integrable (fun x : ℝ => max (a - x) 0) μ ∧ Integrable (fun x : ℝ => max (x - a) 0) μ :=
  ⟨((integrable_const a).sub hint).pos_part, (hint.sub (integrable_const a)).pos_part⟩

lemma nvCost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (a b q : ℝ) :
    nvCost μ a b q = a * ∫ x, max (q - x) 0 ∂μ + b * ∫ x, max (x - q) 0 ∂μ := by
  unfold nvCost
  rw [integral_add ((pos_int μ hint q).1.const_mul a) ((pos_int μ hint q).2.const_mul b),
    integral_const_mul, integral_const_mul]

lemma pos_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c : ℝ) :
    ∫ x, max (c - x) 0 ∂μ - ∫ x, max (x - c) 0 ∂μ = c - ∫ x, x ∂μ := by
  rw [← integral_sub (pos_int μ hint c).1 (pos_int μ hint c).2]
  have : (fun x : ℝ => max (c - x) 0 - max (x - c) 0) = fun x => c - x := by
    funext x
    rcases le_total x c with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [this, integral_sub (integrable_const c) hint, integral_const]
  simp

lemma ship_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c q : ℝ) (hcq : c ≤ q) :
    ∫ x, max (min q x - c) 0 ∂μ = ∫ x, max (x - c) 0 ∂μ - ∫ x, max (x - q) 0 ∂μ := by
  rw [← integral_sub (pos_int μ hint c).2 (pos_int μ hint q).2]
  congr 1; funext x
  rcases le_total x q with h | h
  · rw [min_eq_right h, max_eq_right (a := x - q) (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (a := q - c) (by linarith),
      max_eq_left (a := x - c) (by linarith), max_eq_left (a := x - q) (by linarith)]; ring

lemma ship_ge (μ : Measure ℝ) (c q : ℝ) (hqc : q ≤ c) :
    ∫ x, max (min q x - c) 0 ∂μ = 0 := by
  have : (fun x : ℝ => max (min q x - c) 0) = fun _ => 0 := by
    funext x; exact max_eq_right (by linarith [min_le_left q x])
  rw [this, integral_zero]

/-- On `{c ≤ q}`: `H(c, q) = N₁(q) + N₂(c) + u E[D]`. -/
lemma total_le (P : Params) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c q : ℝ) (hcq : c ≤ q) :
    totalCost P μ c q = nvCost μ P.co (P.cu - P.uE) q + nvCost μ P.u (P.uE - P.u) c
      + P.u * ∫ x, x ∂μ := by
  have h1 := pos_sub μ hint c
  unfold totalCost
  rw [ship_le μ hint c q hcq, ← nvCost, nvCost_eq μ hint, nvCost_eq μ hint, nvCost_eq μ hint]
  linear_combination (-P.u) * h1

/-- On `{q ≤ c}`: `H(c, q) = G(q) + u c`. -/
lemma total_ge (P : Params) (μ : Measure ℝ) (c q : ℝ) (hqc : q ≤ c) :
    totalCost P μ c q = nvCost μ P.co P.cu q + P.u * c := by
  unfold totalCost; rw [ship_ge μ c q hqc, ← nvCost]; ring

lemma chain_eq (P : Params) (μ : Measure ℝ) (c q : ℝ) :
    chainProfit P μ c q = (∫ x, x ∂μ) * (P.p - P.cProc) - totalCost P μ c q := by
  unfold chainProfit totalCost; ring

/-- Moving `c` down to `q` never raises the cost, and strictly lowers it when `c > q`. -/
lemma total_diag (P : Params) (μ : Measure ℝ) (c q : ℝ) (hqc : q ≤ c) :
    totalCost P μ q q + P.u * (c - q) = totalCost P μ c q := by
  rw [total_ge P μ c q hqc, total_ge P μ q q le_rfl]; ring

/-- On the diagonal: `H(q, q) = N_{c_o + u, c_u − u}(q) + u E[D]`. -/
lemma total_diag_nv (P : Params) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (q : ℝ) :
    totalCost P μ q q = nvCost μ (P.co + P.u) (P.cu - P.u) q + P.u * ∫ x, x ∂μ := by
  have h1 := pos_sub μ hint q
  rw [total_ge P μ q q le_rfl, nvCost_eq μ hint, nvCost_eq μ hint]
  linear_combination (-P.u) * h1

lemma firstBest_iff (P : Params) (μ : Measure ℝ) (c q : ℝ) :
    FirstBest P μ c q ↔ 0 ≤ c ∧ 0 ≤ q ∧
      ∀ c' q' : ℝ, 0 ≤ c' → 0 ≤ q' → totalCost P μ c q ≤ totalCost P μ c' q' := by
  unfold FirstBest
  simp only [chain_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun c' q' a b => by linarith [h3 c' q' a b]⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun c' q' a b => by linarith [h3 c' q' a b]⟩

/-- It suffices to beat every pair with `c' ≤ q'`. -/
lemma firstBest_of (P : Params) (hSh : P.Shipping) (μ : Measure ℝ) (c q : ℝ) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (h : ∀ c' q' : ℝ, 0 ≤ c' → c' ≤ q' → totalCost P μ c q ≤ totalCost P μ c' q') :
    FirstBest P μ c q := by
  rw [firstBest_iff]
  refine ⟨hc, hq, fun c' q' hc' hq' => ?_⟩
  rcases le_total c' q' with h' | h'
  · exact h c' q' hc' h'
  · have := total_diag P μ c' q' h'
    have := h q' q' hq' le_rfl
    nlinarith [hSh.u_pos]

lemma firstBest_le (P : Params) (hSh : P.Shipping) (μ : Measure ℝ) (c q : ℝ) (h : FirstBest P μ c q) : c ≤ q := by
  rw [firstBest_iff] at h
  by_contra hlt; rw [not_le] at hlt
  have := total_diag P μ c q hlt.le
  have := h.2.2 q q h.2.1 h.2.1
  nlinarith [hSh.u_pos]

lemma cdf_inj (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : cdf μ x = cdf μ y) (h1 : cdf μ x < 1) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · have := hD.strictMonoOn_cdf ⟨hx, h1⟩ ⟨hy, h ▸ h1⟩ hl; linarith
  · exact he
  · have := hD.strictMonoOn_cdf ⟨hy, h ▸ h1⟩ ⟨hx, h1⟩ hg; linarith

end ShippingContracts.ThmFour

open ShippingContracts ShippingContracts.ThmFour in
theorem solution (P : Params) (hPr : P.Prices) (hSh : P.Shipping) (hSC : P.uE ≤ P.cu)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) :
    (∃ cap q : ℝ, FirstBest P μ cap q) ∧
    (CaseA P → ∀ cap q : ℝ, FirstBest P μ cap q ↔
        (0 ≤ cap ∧ cdf μ cap = (P.uE - P.u) / P.uE ∧
          0 ≤ q ∧ cdf μ q = (P.cu - P.uE) / (P.co + (P.cu - P.uE)))) ∧
    (¬ CaseA P → ∀ cap q : ℝ, FirstBest P μ cap q ↔
        (cap = q ∧ 0 ≤ q ∧ cdf μ q = (P.cu - P.u) / (P.co + P.cu))) := by
  have hco : 0 < P.co := by have := hPr.s_lt_cProc; unfold Params.co; linarith
  have hu := hSh.u_pos
  have huu := hSh.u_le_uE
  have hint := hD.integrable
  have hue : 0 < P.uE := by linarith
  -- targets in the `a / (a + c_o)` form of `nv_argmin`
  have tc : (P.uE - P.u) / P.uE = (P.uE - P.u) / ((P.uE - P.u) + P.u) := by ring_nf
  have tq : (P.cu - P.uE) / (P.co + (P.cu - P.uE)) =
      (P.cu - P.uE) / ((P.cu - P.uE) + P.co) := by ring_nf
  have td : (P.cu - P.u) / (P.co + P.cu) = (P.cu - P.u) / ((P.cu - P.u) + (P.co + P.u)) := by
    ring_nf
  have tc1 : (P.uE - P.u) / P.uE < 1 := by rw [div_lt_one hue]; linarith
  have tq1 : (P.cu - P.uE) / (P.co + (P.cu - P.uE)) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have td1 : (P.cu - P.u) / (P.co + P.cu) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨c0, hc0, hFc0⟩ := exists_quantile μ hD _ (div_nonneg (by linarith) hue.le) tc1
  obtain ⟨q2, hq2, hFq2⟩ := exists_quantile μ hD _
    (div_nonneg (by linarith) (by linarith)) tq1
  obtain ⟨qd, hqd, hFqd⟩ := exists_quantile μ hD _
    (div_nonneg (by linarith) (by linarith)) td1
  have A1 := nv_argmin μ hD P.co (P.cu - P.uE) hco (by linarith)
  have A2 := nv_argmin μ hD P.u (P.uE - P.u) hu (by linarith)
  -- case a: the two fractiles are ordered
  have htgt : CaseA P →
      (P.uE - P.u) / P.uE < (P.cu - P.uE) / (P.co + (P.cu - P.uE)) := by
    intro hA
    rw [div_lt_div_iff₀ hue (by linarith)]
    unfold CaseA at hA; nlinarith
  have caseA_lt : CaseA P → c0 < q2 := by
    intro hA
    have hlt : cdf μ c0 < cdf μ q2 := by rw [hFc0, hFq2]; exact htgt hA
    by_contra h; rw [not_lt] at h; have := monotone_cdf μ h; linarith
  have caseA_iff : CaseA P → ∀ cap q : ℝ, FirstBest P μ cap q ↔
      (0 ≤ cap ∧ cdf μ cap = (P.uE - P.u) / P.uE ∧
        0 ≤ q ∧ cdf μ q = (P.cu - P.uE) / (P.co + (P.cu - P.uE))) := by
    intro hA c q
    have hlt := caseA_lt hA
    constructor
    · intro h
      have hcq := firstBest_le P hSh μ c q h
      rw [firstBest_iff] at h
      obtain ⟨hc, hq, hmin⟩ := h
      have hm := hmin c0 q2 hc0 hq2
      rw [total_le P μ hint c q hcq, total_le P μ hint c0 q2 hlt.le] at hm
      have m1 := (A1 q2 hq2 (by rw [hFq2, tq])).1 q
      have m2 := (A2 c0 hc0 (by rw [hFc0, tc])).1 c
      refine ⟨hc, ?_, hq, ?_⟩
      · by_contra hne
        have := (A2 c0 hc0 (by rw [hFc0, tc])).2 c hc (by rwa [← tc]); linarith
      · by_contra hne
        have := (A1 q2 hq2 (by rw [hFq2, tq])).2 q hq (by rwa [← tq]); linarith
    · rintro ⟨hc, hFc, hq, hFq⟩
      have hcq : c ≤ q := by
        by_contra h; rw [not_le] at h; have := monotone_cdf μ h.le
        rw [hFc, hFq] at this; linarith [htgt hA]
      refine firstBest_of P hSh μ c q hc hq (fun c' q' hc' hcq' => ?_)
      rw [total_le P μ hint c q hcq, total_le P μ hint c' q' hcq']
      have m1 := (A1 q hq (by rw [hFq, tq])).1 q'
      have m2 := (A2 c hc (by rw [hFc, tc])).1 c'
      linarith
  have caseB_iff : ¬ CaseA P → ∀ cap q : ℝ, FirstBest P μ cap q ↔
      (cap = q ∧ 0 ≤ q ∧ cdf μ q = (P.cu - P.u) / (P.co + P.cu)) := by
    intro hB
    unfold CaseA at hB; rw [not_lt] at hB
    have hcc : P.co + P.cu ≠ 0 := (by linarith : 0 < P.co + P.cu).ne'
    set g1 := (P.co + (P.cu - P.uE)) * cdf μ qd - (P.cu - P.uE) with hg1
    have hg2 : (P.u + (P.uE - P.u)) * cdf μ qd - (P.uE - P.u) = -g1 := by
      rw [hg1, hFqd]; field_simp; ring
    have hg1nn : 0 ≤ g1 := by
      have : g1 * (P.co + P.cu) = P.co * (P.uE - P.u) - P.u * (P.cu - P.uE) := by
        rw [hg1, hFqd]; field_simp; ring
      by_contra h; rw [not_le] at h
      have : g1 * (P.co + P.cu) < 0 := mul_neg_of_neg_of_pos h (by linarith)
      linarith
    -- `H(c, q) − H(q_d, q_d) ≥ g₁ (q − c)` on `{c ≤ q}`
    have lb : ∀ c q : ℝ, c ≤ q →
        nvCost μ P.co (P.cu - P.uE) qd - nvCost μ P.co (P.cu - P.uE) q
          + (nvCost μ P.u (P.uE - P.u) qd - nvCost μ P.u (P.uE - P.u) c) + g1 * (q - c) ≤ 0
          ∧ totalCost P μ qd qd + g1 * (q - c) ≤ totalCost P μ c q := by
      intro c q hcq
      have s1 := nv_subgrad μ hint P.co (P.cu - P.uE) hco.le (by linarith) qd q
      have s2 := nv_subgrad μ hint P.u (P.uE - P.u) hu.le (by linarith) qd c
      rw [hg2] at s2
      rw [total_le P μ hint c q hcq, total_le P μ hint qd qd le_rfl]
      constructor <;> nlinarith
    have hD1 := (nv_argmin μ hD (P.co + P.u) (P.cu - P.u) (by linarith) (by linarith))
    intro c q
    constructor
    · intro h
      have hcq := firstBest_le P hSh μ c q h
      rw [firstBest_iff] at h
      obtain ⟨hc, hq, hmin⟩ := h
      have hm := hmin qd qd hqd hqd
      have hl := lb c q hcq
      rcases hg1nn.lt_or_eq with hpos | hzero
      · have hqc : q = c := by
          by_contra hne
          have : 0 < g1 * (q - c) := mul_pos hpos (lt_of_le_of_ne (by linarith) (Ne.symm
            (fun h => hne (by linarith))))
          linarith [hl.2]
        subst hqc
        refine ⟨rfl, hq, ?_⟩
        by_contra hne
        have := (hD1 qd hqd (by rw [hFqd, td])).2 q hq (by rwa [← td])
        rw [total_diag_nv P μ hint, total_diag_nv P μ hint] at hm
        linarith
      · -- `g₁ = 0`: both newsvendor pieces are at their minima, so `F(c) = F(q) = F(q_d)`
        have e1 : cdf μ qd = (P.cu - P.uE) / ((P.cu - P.uE) + P.co) := by
          rw [eq_div_iff (by linarith)]; linarith
        have e2 : cdf μ qd = (P.uE - P.u) / ((P.uE - P.u) + P.u) := by
          rw [eq_div_iff (by linarith)]; linarith [hg2]
        have m1 := (A1 qd hqd e1)
        have m2 := (A2 qd hqd e2)
        rw [total_le P μ hint c q hcq, total_le P μ hint qd qd le_rfl] at hm
        have fq : cdf μ q = cdf μ qd := by
          by_contra hne; rw [e1] at hne
          have := m1.2 q hq hne; linarith [m2.1 c]
        have fc : cdf μ c = cdf μ qd := by
          by_contra hne; rw [e2] at hne
          have := m2.2 c hc hne; linarith [m1.1 q]
        have h1 : cdf μ qd < 1 := by rw [hFqd]; exact td1
        have hcq' := cdf_inj μ hD c qd hc hqd fc (by rw [fc]; exact h1)
        have hqq' := cdf_inj μ hD q qd hq hqd fq (by rw [fq]; exact h1)
        exact ⟨by rw [hcq', hqq'], hq, by rw [fq, hFqd]⟩
    · rintro ⟨hcq, hq, hFq⟩
      rw [hcq]
      have hqd_eq := cdf_inj μ hD q qd hq hqd (by rw [hFq, hFqd]) (by rw [hFq]; exact td1)
      refine firstBest_of P hSh μ q q hq hq (fun c' q' _ hcq' => ?_)
      have := (lb c' q' hcq').2
      rw [hqd_eq]
      nlinarith
  refine ⟨?_, caseA_iff, ?_⟩
  · by_cases hA : CaseA P
    · exact ⟨c0, q2, (caseA_iff hA c0 q2).2 ⟨hc0, hFc0, hq2, hFq2⟩⟩
    · exact ⟨qd, qd, (caseB_iff hA qd qd).2 ⟨rfl, hqd, hFqd⟩⟩
  · exact caseB_iff
