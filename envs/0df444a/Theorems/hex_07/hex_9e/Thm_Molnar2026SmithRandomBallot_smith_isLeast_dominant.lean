-- Prove2me | Theorems.hex_07.hex_9e.Thm_Molnar2026SmithRandomBallot_smith_isLeast_dominant
-- name    : Molnar2026SmithRandomBallot.smith_isLeast_dominant
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:48:49.68691+00:00
-- url     : https://prove2.me/theorems/079e227e-660e-52d0-bc1e-8748bb43ba3d
-- title:
--   Section 3: the Smith set is the smallest dominant set
-- statement:
--   For a nonempty agenda, the Smith set (intersection of all dominant sets) is itself dominant and is contained in every dominant set.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Section 3 (definition of the Smith set)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem smith_isLeast_dominant {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    IsDominant R A (smith R A) ∧ ∀ D, IsDominant R A D → smith R A ⊆ D := by sorry

end Molnar2026SmithRandomBallot
