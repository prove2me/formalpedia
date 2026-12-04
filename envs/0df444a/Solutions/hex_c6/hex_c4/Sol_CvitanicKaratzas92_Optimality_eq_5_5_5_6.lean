-- Prove2me | solution 1 for CvitanicKaratzas92.Optimality.eq_5_5_5_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:47:11.686147+00:00
-- url     : https://prove2.me/submissions/68b50e18-aef5-4757-b791-891b8a24bec9

import Mathlib
import Definitions.hex_62.hex_e7.Def_CvitanicKaratzas92_Optimality_Utility

open Set
open scoped Topology

namespace CvitanicKaratzas92.Optimality.Eq556

theorem diff_at {U : ℝ → ℝ} (hU : IsUtility U) {a : ℝ} (ha : 0 < a) :
    DifferentiableAt ℝ U a :=
  (hU.2.2.1.differentiableOn one_ne_zero a ha).differentiableAt (Ioi_mem_nhds ha)

theorem tangent {U : ℝ → ℝ} (hU : IsUtility U) {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    U z ≤ U a + deriv U a * (z - a) := by
  have hc := hU.2.1.concaveOn
  rcases lt_trichotomy z a with h | rfl | h
  · have := hc.deriv_le_slope (mem_Ioi.2 hz) (mem_Ioi.2 ha) h (diff_at hU ha)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    nlinarith
  · simp
  · have := hc.slope_le_deriv (mem_Ioi.2 ha) (mem_Ioi.2 hz) h (diff_at hU ha)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith

theorem anti {U : ℝ → ℝ} (hU : IsUtility U) : StrictAntiOn (deriv U) (Ioi 0) :=
  hU.2.1.strictAntiOn_deriv fun _ hx => diff_at hU hx

theorem exists_root {U : ℝ → ℝ} (hU : IsUtility U) {y : ℝ} (hy : 0 < y) :
    ∃ x0, 0 < x0 ∧ deriv U x0 = y := by
  obtain ⟨a, hay, ha0⟩ :=
    ((hU.2.2.2.1.eventually (Filter.eventually_gt_atTop y)).and
      self_mem_nhdsWithin).exists
  obtain ⟨b, hby, hb0⟩ :=
    ((hU.2.2.2.2.eventually (gt_mem_nhds hy)).and (Filter.eventually_gt_atTop 0)).exists
  have hab : a < b := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := anti hU (mem_Ioi.2 hb0) ha0 h
      linarith
    · subst h; linarith
  have hcont : ContinuousOn (deriv U) (Icc a b) :=
    (hU.2.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
      fun t ht => lt_of_lt_of_le (mem_Ioi.1 ha0) ht.1
  obtain ⟨x0, hx0, hx0y⟩ := intermediate_value_Icc' hab.le hcont ⟨hby.le, hay.le⟩
  exact ⟨x0, lt_of_lt_of_le (mem_Ioi.1 ha0) hx0.1, hx0y⟩

theorem invMarginal_spec {U : ℝ → ℝ} (hU : IsUtility U) {y : ℝ} (hy : 0 < y) :
    0 < invMarginal U y ∧ deriv U (invMarginal U y) = y := by
  obtain ⟨x0, hx0, hx0y⟩ := exists_root hU hy
  have : invMarginal U y = x0 := by
    refine IsLeast.csInf_eq ⟨⟨hx0, hx0y.le⟩, fun x hx => ?_⟩
    by_contra h
    push Not at h
    have := anti hU hx.1 hx0 h
    linarith [hx.2]
  rw [this]; exact ⟨hx0, hx0y⟩

theorem conj_eq {U : ℝ → ℝ} (hU : IsUtility U) {x : ℝ} (hx : 0 < x) :
    conj U (deriv U x) = U x - x * deriv U x := by
  refine IsGreatest.csSup_eq ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have := tangent hU hx hz
  nlinarith

theorem le_conj {U : ℝ → ℝ} (hU : IsUtility U) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    U z - z * y ≤ conj U y := by
  obtain ⟨h0, h1⟩ := invMarginal_spec hU hy
  refine le_csSup ⟨U (invMarginal U y) - invMarginal U y * y, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  have := tangent hU h0 hw
  rw [h1] at this
  nlinarith

end CvitanicKaratzas92.Optimality.Eq556

open CvitanicKaratzas92.Optimality CvitanicKaratzas92.Optimality.Eq556 in
theorem solution (U : ℝ → ℝ) (hU : IsUtility U) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    U x + y * (invMarginal U y - x) ≤ U (invMarginal U y) ∧
      conj U (deriv U x) + x * (deriv U x - y) ≤ conj U y := by
  obtain ⟨h0, h1⟩ := invMarginal_spec hU hy
  constructor
  · have := tangent hU h0 hx
    rw [h1] at this
    linarith
  · rw [conj_eq hU hx]
    have := le_conj hU hy hx
    linarith
