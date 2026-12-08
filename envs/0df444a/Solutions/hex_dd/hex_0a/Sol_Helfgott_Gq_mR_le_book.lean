-- Prove2me | solution 1 for Helfgott.Gq_mR_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T05:04:55.266576+00:00
-- url     : https://prove2.me/submissions/e3566bb5-d40a-46a4-9387-f0f7b7daff0e

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

namespace Helfgott

theorem two_le_qt {q : ℕ} (hq : 1 ≤ q) : 2 ≤ qt q := by
  unfold qt; split_ifs with h
  · obtain ⟨k, rfl⟩ := h; omega
  · omega

theorem even_qt (q : ℕ) : Even (qt q) := by
  unfold qt; split_ifs with h
  · exact h
  · exact even_two_mul q

theorem Gq_nonneg (q : ℕ) (R : ℝ) : 0 ≤ Gq q R :=
  Finset.sum_nonneg fun r _ => by positivity

theorem Gq_mono {q : ℕ} {R R' : ℝ} (h : ⌊R⌋₊ ≤ ⌊R'⌋₊) : Gq q R ≤ Gq q R' := by
  unfold Gq
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => by positivity
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
  exact ⟨⟨hr.1.1, hr.1.2.trans h⟩, hr.2⟩

theorem Gq_eq_zero {q : ℕ} {R : ℝ} (h : R < 1) : Gq q R = 0 := by
  unfold Gq
  rw [Finset.sum_eq_zero]
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_Icc] at hr
  have : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.2 h
  omega

theorem mR_le (δ₀ R x : ℝ) (β : ℝ) : mR δ₀ R x β ≤ ⌊2 * R⌋₊ := Nat.findGreatest_le _

theorem mR_spec {δ₀ R x : ℝ} {β : ℝ} (h : mR δ₀ R x β ≠ 0) :
    ((mR δ₀ R x β : ℕ) : ℝ) * |β| * x < δ₀ * R := Nat.findGreatest_of_ne_zero rfl h

theorem aux_gqm {δ₀ Q₀ Q x β C : ℝ} (hx : 0 < x) (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q)
    (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q))) (c : ℕ) (hc : 1 ≤ c) :
    Gq (qt c) ((mR δ₀ Q₀ x β : ℕ) / qt c) ≤ C * Gq (qt c) ((mR δ₀ Q x β : ℕ) / qt c) := by
  set m₀ := mR δ₀ Q₀ x β
  set mQ := mR δ₀ Q x β
  set ct := qt c
  have hct : 2 ≤ ct := two_le_qt hc
  have hctr : (0 : ℝ) < ct := by exact_mod_cast (by omega : 0 < ct)
  rcases lt_or_ge m₀ ct with hlt | hge
  · rw [Gq_eq_zero]
    · exact mul_nonneg hC0 (Gq_nonneg _ _)
    · rw [div_lt_one hctr]; exact_mod_cast hlt
  have hm0 : m₀ ≠ 0 := by omega
  have hm0r : (0 : ℝ) < m₀ := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hm2Q₀ : (m₀ : ℝ) ≤ 2 * Q₀ :=
    le_trans (by exact_mod_cast mR_le δ₀ Q₀ x β) (Nat.floor_le (by linarith))
  have hQ₀0 : (0 : ℝ) < Q₀ := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  set s := 2 * Q₀ / m₀
  have hs1 : 1 ≤ s := by rw [le_div_iff₀ hm0r]; linarith
  have hsct : s ≤ 2 * Q₀ / ct := div_le_div_of_nonneg_left (by linarith) hctr (by exact_mod_cast hge)
  have h := hC ct (by omega) (even_qt c) (le_trans (by exact_mod_cast hge) hm2Q₀) s hs1 hsct
  have e1 : 2 * Q₀ / (s * ct) = m₀ / ct := by simp only [s]; field_simp
  have e2 : 2 * Q / (s * ct) = m₀ * Q / Q₀ / ct := by simp only [s]; field_simp
  rw [e1, e2] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Gq_mono ?_) hC0)
  have hn : ⌊(m₀ : ℝ) * Q / Q₀⌋₊ ≤ mQ := by
    apply Nat.le_findGreatest
    · apply Nat.le_floor
      refine le_trans (Nat.floor_le (by positivity)) ?_
      rw [div_le_iff₀ hQ₀0]; nlinarith
    · have hP := mR_spec hm0
      have hfl : (⌊(m₀ : ℝ) * Q / Q₀⌋₊ : ℝ) ≤ m₀ * Q / Q₀ := Nat.floor_le (by positivity)
      have hb : 0 ≤ |β| * x := by positivity
      calc (⌊(m₀ : ℝ) * Q / Q₀⌋₊ : ℝ) * |β| * x ≤ m₀ * Q / Q₀ * |β| * x := by
            rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hfl hb
        _ = Q / Q₀ * ((m₀ : ℝ) * |β| * x) := by ring
        _ < Q / Q₀ * (δ₀ * Q₀) := by
            exact mul_lt_mul_of_pos_left hP (by positivity)
        _ = δ₀ * Q := by field_simp
  rw [Nat.floor_div_natCast, Nat.floor_div_eq_div]
  exact Nat.div_le_div_right hn

end Helfgott




theorem solution {δ₀ Q₀ Q x β C : ℝ} (hx : 0 < x) (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q)
    (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q))) (c : ℕ) (hc : 1 ≤ c) :
    Gq (qt c) ((mR δ₀ Q₀ x β : ℕ) / qt c) ≤ C * Gq (qt c) ((mR δ₀ Q x β : ℕ) / qt c) :=
  Helfgott.aux_gqm hx hQ₀ hQQ hC0 hC c hc
