-- Prove2me | Theorems.hex_14.hex_68.Thm_ElliottHalberstam_abs_EPrimitive_sub_ELarge_le
-- name    : ElliottHalberstam.abs_EPrimitive_sub_ELarge_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:30.689433+00:00
-- url     : https://prove2.me/theorems/14687299-748f-5758-8516-3aadc995d325
-- title:
--   Dropping small-conductor characters changes the maximum by at most their mass
-- statement:
--   Comparing the maxima does not require the maximising residues to agree.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean#L71-L91

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.abs_EPrimitive_sub_ELarge_le (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    |EPrimitive x q - ELarge x D q| ≤ smallConductorMass x D q := by sorry
