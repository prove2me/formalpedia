-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_terminal_overshoot_restart_split
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:49:35.794176+00:00
-- url     : https://prove2.me/submissions/4cfd61a9-b9b7-4c31-8998-49752a3b6d6a

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_b0.hex_b6.Thm_Kyprianou_Ch08_StageB_source_result81_restart_payoff_split
import Theorems.hex_92.hex_20.Thm_Kyprianou_Ch08_StageB_source_result81_no_positive_jumps
import Theorems.hex_37.hex_36.Thm_Kyprianou_Ch08_StageB_source_result81_strict_exit_geometry

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x a y : ℝ)
    (ha : 0 < a) (hxa : x ≤ a) :
    let L := tauMinus (shifted D.X x) 0
    let U := tauPlus (shifted D.X x) a
    let Z := fun (w : Ω) (t s : ℝ≥0) => D.X (t + s) w - D.X t w
    let R := fun (w : Ω) (t : ℝ≥0) =>
      tauMinus (fun s (_ : Unit) => a + Z w t s) 0 ()
    ∀ᵐ w ∂P,
      (L w ≠ ⊤ ∧ -(x + D.X ((L w).untopD 0) w) ≤ y) ↔
      (L w < U w ∧ -(x + D.X ((L w).untopD 0) w) ≤ y) ∨
        (U w < L w ∧
          R w ((U w).untopD 0) ≠ ⊤ ∧
          -(a + Z w ((U w).untopD 0) ((R w ((U w).untopD 0)).untopD 0)) ≤ y) := by
  classical
  let L := tauMinus (shifted D.X x) 0
  let U := tauPlus (shifted D.X x) a
  let Z := fun (w : Ω) (t s : ℝ≥0) => D.X (t+s) w - D.X t w
  let R := fun (w : Ω) (t : ℝ≥0) => tauMinus (fun s (_ : Unit) => a + Z w t s) 0 ()
  change ∀ᵐ w ∂P, (L w ≠ ⊤ ∧ -(x + D.X ((L w).untopD 0) w) ≤ y) ↔
    (L w < U w ∧ -(x + D.X ((L w).untopD 0) w) ≤ y) ∨
      (U w < L w ∧ R w ((U w).untopD 0) ≠ ⊤ ∧
      -(a + Z w ((U w).untopD 0) ((R w ((U w).untopD 0)).untopD 0)) ≤ y)
  have hj := source_result81_no_positive_jumps Ω P D
  have h0 := source_result81_restart_payoff_split Ω P D hj 0 x a le_rfl ha hxa
  have h1 := source_result81_restart_payoff_split Ω P D hj 1 x a zero_le_one ha hxa
  filter_upwards [h0, h1, D.levy.cadlag_ae, hj] with w h0 h1 hc hj
  change (L w ≠ ⊤ ∧ -(x + D.X ((L w).untopD 0) w) ≤ y) ↔ _
  have hD : ∀ q : ℝ, q = 0 ∨ q = 1 →
      discountedAt q (L w) =
        (if L w < U w then discountedAt q (L w) else 0) +
        (if U w < L w then WithTop.recTopCoe 0 (fun t =>
          discountedAt q (t : WithTop ℝ≥0) * discountedAt q (R w t)) (U w) else 0) := by
    intro q hq
    rcases hq with rfl | rfl
    · exact h0
    · exact h1
  clear h0 h1
  let f := fun t => x + D.X t w
  have hstart : f 0 ≤ a := by simpa [f, D.levy.start_zero] using hxa
  have hfc : IsCadlag f := by
    intro t
    obtain ⟨hR, l, hL⟩ := hc t
    exact ⟨continuousWithinAt_const.add hR, x+l, tendsto_const_nhds.add hL⟩
  have hfj (s : ℝ≥0) (l : ℝ) (hs : 0 < s)
      (hl : Tendsto f (nhdsWithin s (Iio s)) (nhds l)) : f s ≤ l := by
    have hl' : Tendsto (fun t => D.X t w) (nhdsWithin s (Iio s)) (nhds (l-x)) := by
      have xx : Tendsto (fun _ : ℝ≥0 => x) (nhdsWithin s (Iio s)) (nhds x) := tendsto_const_nhds
      convert hl.sub xx using 1
      ext t
      simp [f]
    dsimp [f]
    linarith [hj s (l-x) hs hl']
  have hgeo := source_result81_strict_exit_geometry f a ha hstart hfc hfj
  change (∀ t : ℝ≥0, U w = (t : WithTop ℝ≥0) → f t = a) ∧
    (L w = U w → L w = ⊤) at hgeo
  rcases lt_trichotomy (L w) (U w) with h | h | h
  · have hL : L w ≠ ⊤ := ne_of_lt (h.trans_le le_top)
    simp [h, hL, h.asymm]
  · have hL := hgeo.2 h
    have hU : U w = ⊤ := h.symm.trans hL
    simp [hL, hU]
  · have hU : U w ≠ ⊤ := ne_of_lt (h.trans_le le_top)
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hU
    have hcontact : x + D.X t w = a := hgeo.1 t ht.symm
    have hJ (q : ℝ) (hq : q = 0 ∨ q = 1) :
        discountedAt q (L w) =
          discountedAt q (t : WithTop ℝ≥0) * discountedAt q (R w t) := by
      rw [hD q hq, if_neg h.asymm, if_pos h, ← ht, zero_add]
      rfl
    have htD : (U w).untopD 0 = t := by rw [← ht]; rfl
    change (L w ≠ ⊤ ∧ -(x + D.X ((L w).untopD 0) w) ≤ y) ↔
      (L w < U w ∧ _) ∨ (U w < L w ∧ R w ((U w).untopD 0) ≠ ⊤ ∧ _)
    rw [htD]
    simp only [not_lt.mpr h.le, h, false_and, false_or, true_and]
    by_cases hR : R w t = ⊤
    · have hL : L w = ⊤ := by
        by_contra hn
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hn
        simpa [← hu, hR, discountedAt] using hJ 0 (Or.inl rfl)
      simp [hL, hR]
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hR
      have hL : L w ≠ ⊤ := by
        intro hL
        simpa [hL, ← hs, discountedAt] using hJ 0 (Or.inl rfl)
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hL
      have htime : u = t + s := by
        have eq := hJ 1 (Or.inr rfl)
        rw [← hu, ← hs] at eq
        simp only [discountedAt, neg_mul, one_mul, ← Real.exp_add] at eq
        exact NNReal.eq (by push_cast; linarith [Real.exp_injective eq])
      rw [← hu, ← hs]
      simp only [WithTop.untopD_coe]
      have hval : -(x + D.X (t+s) w) = -(a + Z w t s) := by
        dsimp [Z]
        linarith
      rw [htime, hval]
      exact ⟨fun h => ⟨WithTop.coe_ne_top, h.2⟩,
        fun h => ⟨WithTop.coe_ne_top, h.2⟩⟩
