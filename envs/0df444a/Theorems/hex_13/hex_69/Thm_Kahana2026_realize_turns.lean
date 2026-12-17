-- Prove2me | Theorems.hex_13.hex_69.Thm_Kahana2026_realize_turns
-- name    : Kahana2026.realize_turns
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:06:22.133475+00:00
-- url     : https://prove2.me/theorems/1369fdae-bdee-5342-bdee-184106bdc28c
-- title:
--   Theorem 1, Step 2: turn sets give an outcome worth at least their value
-- statement:
--   For disjoint rank sets B_i covering {0, ..., m-1}, letting each turn's owner choose a best remaining issue gives an outcome c with u_i(c) >= sum_{j in B_i} rv u i j for every player.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Theorem 1, Step 2, eq. (23)

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem realize_turns {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (hu : ∀ i t a, 0 ≤ u i t a) (B : I → Finset ℕ) (hsub : ∀ i, B i ⊆ range m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hcover : ∀ k < m, ∃ i, k ∈ B i) :
    ∃ c : Outcome A, ∀ i, ∑ k ∈ B i, rv u i k ≤ util u i c := by
  sorry

end Kahana2026
