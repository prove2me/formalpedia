-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_exact_penalty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:18:32.890997+00:00
-- url     : https://prove2.me/submissions/a2085ef3-ef87-41c4-82af-d385a7e0f9ff

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, Φ x + ∑ ip, τ x ip * (y ip - x ip) ≤ Φ y)
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ) (l : J → ℝ) (x : N.Flow)
    (hl : ∀ j, lo j ≤ l j ∧ l j ≤ hi j)
    (hx : x ∈ N.WE τ (Inst.constExt g) l)
    (hup : ∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x)
    (hdown : ∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j) :
    ∀ y ∈ N.feasible,
      Φ x + ∑ j, (lo j * Inst.totalExt (Inst.constExt g) j x +
          (hi j - lo j) * max 0 (Inst.totalExt (Inst.constExt g) j x - B j)) ≤
        Φ y + ∑ j, (lo j * Inst.totalExt (Inst.constExt g) j y +
          (hi j - lo j) * max 0 (Inst.totalExt (Inst.constExt g) j y - B j)) := by
  intro y hy
  set G : J → N.Flow → ℝ := fun j z => Inst.totalExt (Inst.constExt g) j z with hG
  have hxF : x ∈ N.feasible := hx.1
  -- variational inequality for the priced costs
  have hvi := (lemma_3_1 N (Inst.pricedCost τ (Inst.constExt g) l) x hxF).mp hx y hy
  have hsplit : ∑ ip, Inst.pricedCost τ (Inst.constExt g) l x ip * (y ip - x ip) =
      ∑ ip, τ x ip * (y ip - x ip) + ∑ j, l j * (G j y - G j x) := by
    simp only [Inst.pricedCost, Inst.constExt, hG, Inst.totalExt, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
  have hpot := hΦ x hxF y hy
  have hmain : Φ x + ∑ j, l j * G j x ≤ Φ y + ∑ j, l j * G j y := by
    have : ∑ j, l j * (G j y - G j x) = ∑ j, l j * G j y - ∑ j, l j * G j x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- per-pollutant identities
  have hxeq : ∀ j, lo j * G j x + (hi j - lo j) * max 0 (G j x - B j) =
      l j * G j x - (l j - lo j) * B j := by
    intro j
    obtain ⟨h1, h2⟩ := hl j
    rcases lt_trichotomy (G j x) (B j) with hlt | heq | hgt
    · have hl' : l j = lo j := by
        by_contra hne
        have := hup j (lt_of_le_of_ne h1 (Ne.symm hne))
        simp only [hG] at hlt; linarith
      rw [max_eq_left (by linarith), hl']; ring
    · rw [heq, sub_self, max_self]; ring
    · have hh : l j = hi j := by
        by_contra hne
        have := hdown j (lt_of_le_of_ne h2 hne)
        simp only [hG] at hgt; linarith
      rw [max_eq_right (by linarith), hh]; ring
  have hyge : ∀ j, l j * G j y - (l j - lo j) * B j ≤
      lo j * G j y + (hi j - lo j) * max 0 (G j y - B j) := by
    intro j
    obtain ⟨h1, h2⟩ := hl j
    rcases le_total (G j y) (B j) with h | h
    · rw [max_eq_left (by linarith)]
      nlinarith
    · rw [max_eq_right (by linarith)]
      nlinarith
  have e1 : ∑ j, (lo j * G j x + (hi j - lo j) * max 0 (G j x - B j)) =
      ∑ j, l j * G j x - ∑ j, (l j - lo j) * B j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hxeq j
  have e2 : ∑ j, l j * G j y - ∑ j, (l j - lo j) * B j ≤
      ∑ j, (lo j * G j y + (hi j - lo j) * max 0 (G j y - B j)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hyge j
  change Φ x + ∑ j, (lo j * G j x + (hi j - lo j) * max 0 (G j x - B j)) ≤
    Φ y + ∑ j, (lo j * G j y + (hi j - lo j) * max 0 (G j y - B j))
  linarith
