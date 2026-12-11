-- Prove2me | Theorems.hex_17.hex_35.Thm_Molnar2026SmithRandomBallot_srb_mutual_majority
-- name    : Molnar2026SmithRandomBallot.srb_mutual_majority
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:49:50.855938+00:00
-- url     : https://prove2.me/theorems/173514dd-a663-5e2c-b7ec-2c4e1affc826
-- title:
--   Corollary 5.5 (vi): the mutual-majority criterion
-- statement:
--   If a strict majority of voters rank every member of a nonempty set D (inside A) above every other candidate of A, every candidate outside D has SRB probability zero.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Corollary 5.5 (vi)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem srb_mutual_majority {n : ℕ} {A D : Finset α} {R : Profile α n} (hDA : D ⊆ A)
    (hD : D.Nonempty)
    (hmaj : n < 2 * (Finset.univ.filter fun i => ∀ x ∈ D, ∀ y ∈ A, y ∉ D → Prefers (R i) x y).card)
    {z : α} (hz : z ∉ D) : srb R A z = 0 := by sorry

end Molnar2026SmithRandomBallot
