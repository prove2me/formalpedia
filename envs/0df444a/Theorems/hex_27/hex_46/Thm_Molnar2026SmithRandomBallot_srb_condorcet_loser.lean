-- Prove2me | Theorems.hex_27.hex_46.Thm_Molnar2026SmithRandomBallot_srb_condorcet_loser
-- name    : Molnar2026SmithRandomBallot.srb_condorcet_loser
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:49:40.747133+00:00
-- url     : https://prove2.me/theorems/274605f5-9307-58e2-9956-fe9862707f4e
-- title:
--   Corollary 5.5 (v): Condorcet-loser exclusion
-- statement:
--   On an agenda of at least two candidates, a candidate beaten by every opponent has SRB probability zero.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Corollary 5.5 (v)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem srb_condorcet_loser {n : ℕ} {A : Finset α} {R : Profile α n} (hA : 2 ≤ A.card) {y : α}
    (hy : y ∈ A) (hlose : ∀ z ∈ A, z ≠ y → Beats R z y) : srb R A y = 0 := by sorry

end Molnar2026SmithRandomBallot
