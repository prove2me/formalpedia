-- Prove2me | Theorems.hex_3d.hex_6b.Thm_AugmentedRank_exists_even_subfamily
-- name    : AugmentedRank.exists_even_subfamily
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:20.163988+00:00
-- url     : https://prove2.me/theorems/3d6bdc09-7460-57bd-9ff6-4e82efc833fd
-- title:
--   More than r(I) columns of Ã (repetitions allowed) are linearly dependent over 𝔽₂, so a nonempty subfamily sums to zero
-- statement:
--   More than `r(I)` columns of `Ã` (repetitions allowed) are linearly dependent over `𝔽₂`, so a nonempty subfamily sums to zero: it has even size and its exponent vectors sum to an even vector.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Rounding.lean#L42-L80

import Mathlib
import Definitions.hex_91.hex_25.Def_AR_Rounding

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.exists_even_subfamily {ι : Type*} (f : ι → Finset (Fin n)) (hf : ∀ j, f j ∈ E)
    (T : Finset ι) (hT : augRank E < T.card) :
    ∃ S ⊆ T, S.Nonempty ∧ Even S.card ∧ ∀ i, Even (∑ j ∈ S, ind (f j) i) := by sorry
