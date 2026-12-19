-- Prove2me | solution 1 for ChoresWMMS.capped_price_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:15:10.133859+00:00
-- url     : https://prove2.me/submissions/57ef2298-121a-4016-a410-07ba718f1b4d

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]
    (w : N → ℝ) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ : ℝ) (lam : N → ℝ) (p : M → ℝ)
    (hdual : ∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h)
    (u : ℝ) (hu : 0 < u) (a : N) (ha : lam a ≤ u) :
    ∃ B : M → N, ∀ j,
      ∑ h ∈ univ.filter (fun h => B h = j), min (p h) (ρ * u * w a) ≤ u * w j := by
  obtain ⟨B, hB⟩ := hpack a
  refine ⟨B, fun j => ?_⟩
  have hpt : ∀ h, min (p h) (ρ * u * w a) ≤ u * c a h := by
    intro h
    by_cases hel : c a h ≤ ρ * w a
    · have h1 := hdual a h hel
      have h2 : lam a * c a h ≤ u * c a h := mul_le_mul_of_nonneg_right ha (hc a h)
      exact (min_le_left _ _).trans (h1.trans h2)
    · push Not at hel
      have : ρ * u * w a ≤ u * c a h := by nlinarith
      exact (min_le_right _ _).trans this
  calc ∑ h ∈ univ.filter (fun h => B h = j), min (p h) (ρ * u * w a)
      ≤ ∑ h ∈ univ.filter (fun h => B h = j), u * c a h := Finset.sum_le_sum fun h _ => hpt h
    _ = u * ∑ h ∈ univ.filter (fun h => B h = j), c a h := by rw [Finset.mul_sum]
    _ ≤ u * w j := mul_le_mul_of_nonneg_left (hB j) hu.le
