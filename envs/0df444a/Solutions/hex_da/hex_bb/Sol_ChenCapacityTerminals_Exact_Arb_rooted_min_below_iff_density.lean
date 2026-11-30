-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.rooted_min_below_iff_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:25:07.714292+00:00
-- url     : https://prove2.me/submissions/34bfa1a7-661d-44cb-9efd-0cb3ecbd42f1

import Theorems.hex_95.hex_2a.Thm_ChenCapacityTerminals_Exact_Arb_assignment_network_entering

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Arb

open Finset in
theorem solution {V E : Type} [DecidableEq V] (edges : Finset E) (p₁ p₂ : E → V)
    (c s : E → ℝ) (q : ℝ) (hloop : ∀ e ∈ edges, p₁ e ≠ p₂ e) :
    -- some nonempty rooted side of the directed assignment network has value below q ...
    (∃ U : Finset V, U.Nonempty ∧
      ((U.sum fun x => q - edges.sum fun e =>
          (if p₁ e = x then s e else 0) + (if p₂ e = x then c e - s e else 0)) +
        (edges.sum fun e => if p₂ e ∉ U ∧ p₁ e ∈ U then s e else 0) +
        (edges.sum fun e => if p₁ e ∉ U ∧ p₂ e ∈ U then c e - s e else 0)) < q) ↔
    -- ... iff some vertex set with at least two vertices has density c(E[U])/(|U|-1) above q
    (∃ U : Finset V, 2 ≤ U.card ∧
      q < (edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) / ((U.card : ℝ) - 1)) := by
  obtain ⟨hid, hthr, hsing⟩ := assignment_network_entering edges p₁ p₂ c s q
  constructor
  · rintro ⟨U, hne, hlt⟩
    rw [hid U] at hlt
    have h := (hthr U).mp hlt
    refine ⟨U, ?_, ?_⟩
    · by_contra hcard
      push Not at hcard
      have h1 : U.card = 1 := by
        have := hne.card_pos
        omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have := hsing hloop x
      rw [Finset.card_singleton] at h this
      push_cast at h this
      linarith
    · have hpos : (0 : ℝ) < (U.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ U.card := by
          by_contra hc
          push Not at hc
          have h1 : U.card = 1 := by
            have := hne.card_pos
            have : U.card < 2 := by exact_mod_cast hc
            omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
          have := hsing hloop x
          rw [Finset.card_singleton] at h this
          push_cast at h this
          linarith
        linarith
      rw [lt_div_iff₀ hpos]
      linarith
  · rintro ⟨U, hcard, hlt⟩
    have hpos : (0 : ℝ) < (U.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ U.card := by exact_mod_cast hcard
      linarith
    refine ⟨U, Finset.card_pos.mp (by omega), ?_⟩
    rw [hid U]
    apply (hthr U).mpr
    rw [lt_div_iff₀ hpos] at hlt
    linarith
