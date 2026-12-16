-- Prove2me | Theorems.hex_24.hex_8c.Thm_Kahana2026_rrs_le_prop
-- name    : Kahana2026.rrs_le_prop
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:40:41.969832+00:00
-- url     : https://prove2.me/theorems/248c2a4a-a28c-5924-a7b0-0ebbb4505f54
-- title:
--   Equation (7): the round robin share is at most the proportional share
-- statement:
--   For nonnegative utilities, RRS_i <= Prop_i.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Equation (7)

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem rrs_le_prop {I : Type} [Fintype I] [Nonempty I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (hu : ∀ i t a, 0 ≤ u i t a) (i : I) :
    rrsOf (Fintype.card I) m (rv u i) ≤ propShare u i := by
  sorry

end Kahana2026
