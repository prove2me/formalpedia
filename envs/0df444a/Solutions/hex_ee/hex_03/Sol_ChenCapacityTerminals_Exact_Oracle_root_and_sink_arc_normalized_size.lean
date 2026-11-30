-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.root_and_sink_arc_normalized_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:12:58.239178+00:00
-- url     : https://prove2.me/submissions/4d329008-1be1-4f55-ac57-a18a0c1b265c

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) :
    let n : ℕ := G.vertices.card
    let M : ℕ := G.size
    -- the root network has normalized size s(G) ≤ 2n ...
    normalizedSize n M G ≤ 2 * n ∧
    -- ... and appending k temporary sink arcs (and a sink vertex) to any network H
    -- raises its normalized size by at most 1 + k
    ∀ (H : Network) (z : ℕ) (extra : List Arc),
      normalizedSize n M ⟨insert z H.vertices, H.arcs ++ extra⟩ ≤
        normalizedSize n M H + 1 + extra.length := by
  intro n M
  have hnM : (n : ℝ) / M ≤ 1 := by
    by_cases hM : M = 0
    · simp [hM]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    rw [div_le_one hMpos]
    exact_mod_cast (show n ≤ M from Nat.le_add_right _ _)
  have hnM0 : (0 : ℝ) ≤ (n : ℝ) / M := by positivity
  refine ⟨?_, ?_⟩
  · unfold normalizedSize
    by_cases hM : M = 0
    · simp [hM]
      show ((G.vertices.card : ℕ) : ℝ) ≤ 2 * ((G.vertices.card : ℕ) : ℝ)
      have : (0 : ℝ) ≤ ((G.vertices.card : ℕ) : ℝ) := by positivity
      linarith
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have hm : (G.arcs.length : ℝ) ≤ M := by
      exact_mod_cast (show G.arcs.length ≤ M from Nat.le_add_left _ _)
    have : (n : ℝ) / M * G.arcs.length ≤ n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    show (G.vertices.card : ℝ) + _ ≤ _
    have : (G.vertices.card : ℝ) = n := rfl
    linarith
  · intro H z extra
    unfold normalizedSize
    simp only [List.length_append]
    have hv : ((insert z H.vertices).card : ℝ) ≤ H.vertices.card + 1 := by
      exact_mod_cast card_insert_le z H.vertices
    push_cast
    have : (n : ℝ) / M * extra.length ≤ extra.length := by
      have : (0 : ℝ) ≤ extra.length := by positivity
      nlinarith
    nlinarith
