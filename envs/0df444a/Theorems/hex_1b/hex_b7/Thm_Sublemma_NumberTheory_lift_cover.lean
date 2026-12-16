-- Prove2me | Theorems.hex_1b.hex_b7.Thm_Sublemma_NumberTheory_lift_cover
-- name    : Sublemma.NumberTheory.lift_cover
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T15:48:38.293863+00:00
-- url     : https://prove2.me/theorems/1bb77c9f-aace-51c2-83f1-448e999bd13d
-- title:
--   Lifting residue coverage from a modulus to its divisors
-- statement:
--   If $M \mid z - x$, $d \mid M$, and $d \mid x - r$, then $d \mid z - r$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/NumberTheory/CoveringSystems.lean

import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Fin.Basic

namespace Sublemma.NumberTheory
lemma lift_cover {M d : ℕ} {z r : ℤ} {x : Fin M}
    (hz : (M : ℤ) ∣ z - (x.val : ℤ)) (hd : d ∣ M)
    (hx : (d : ℤ) ∣ (x.val : ℤ) - r) : (d : ℤ) ∣ z - r := by sorry
end Sublemma.NumberTheory
