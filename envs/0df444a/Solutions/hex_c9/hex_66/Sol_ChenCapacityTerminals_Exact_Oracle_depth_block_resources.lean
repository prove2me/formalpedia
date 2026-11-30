-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.depth_block_resources
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:23:47.082368+00:00
-- url     : https://prove2.me/submissions/a0060f5f-3089-44fa-a49d-b5368792190f

import Theorems.hex_4e.hex_29.Thm_ChenCapacityTerminals_Exact_Oracle_greedy_block_count

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (n M : ℕ) (hn : 0 < n) (hM : 0 < M) (Hs : List Network)
    (hsmall : ∀ H ∈ Hs, normalizedSize n M H ≤ n) :
    ∃ blocks : List (List Network),
      blocks.flatten = Hs ∧
      (blocks.length : ℝ) ≤ 1 + (Hs.map (normalizedSize n M)).sum / n ∧
      ∀ B ∈ blocks,
        (B.map fun H => (H.vertices.card : ℝ)).sum ≤ 2 * n ∧
        (B.map fun H => (H.arcs.length : ℝ)).sum ≤ 2 * M := by
  obtain ⟨bl, hfl, hle, hcnt⟩ := ChenCapacityTerminals.Exact.Oracle.greedy_block_count n M hn Hs hsmall
  refine ⟨bl, hfl, hcnt, ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have split : ∀ B : List Network, (B.map (normalizedSize n M)).sum =
      (B.map fun H => (H.vertices.card : ℝ)).sum +
        (n : ℝ) / M * (B.map fun H => (H.arcs.length : ℝ)).sum := by
    intro B
    induction B with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold normalizedSize; ring
  have nnv : ∀ B : List Network, 0 ≤ (B.map fun H => (H.vertices.card : ℝ)).sum := by
    intro B; apply List.sum_nonneg; intro x hx
    simp only [List.mem_map] at hx; obtain ⟨H, -, rfl⟩ := hx; positivity
  have nna : ∀ B : List Network, 0 ≤ (B.map fun H => (H.arcs.length : ℝ)).sum := by
    intro B; apply List.sum_nonneg; intro x hx
    simp only [List.mem_map] at hx; obtain ⟨H, -, rfl⟩ := hx; positivity
  intro B hB
  have h2 := hle B hB
  rw [split] at h2
  have hv := nnv B
  have ha := nna B
  have hdiv : (0 : ℝ) ≤ (n : ℝ) / M * (B.map fun H => (H.arcs.length : ℝ)).sum := by positivity
  refine ⟨by linarith, ?_⟩
  have : (n : ℝ) / M * (B.map fun H => (H.arcs.length : ℝ)).sum ≤ 2 * n := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hMr] at this
  nlinarith
