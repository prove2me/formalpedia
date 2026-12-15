-- Prove2me | Theorems.hex_26.hex_af.Thm_AugmentedRank_pow_eq_symbolicPow_of_le_card
-- name    : AugmentedRank.pow_eq_symbolicPow_of_le_card
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:46.214234+00:00
-- url     : https://prove2.me/theorems/26af371b-2b31-5e00-90f2-ba8c4c2d45d4
-- title:
--   Remark 3.2 / Montaño–Núñez-Betancourt, Theorem 4.8
-- statement:
--   **Remark 3.2 / Montaño–Núñez-Betancourt, Theorem 4.8.** It suffices to check `t ≤ ⌈μ(I)/2⌉`, where `μ(I) = |E|` is the number of generators.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Ideal.lean#L294-L301

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.pow_eq_symbolicPow_of_le_card (E : Finset (Finset (Fin n)))
    (h : ∀ t, 1 ≤ t → t ≤ (E.card + 1) / 2 →
      sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t)
    (t : ℕ) : sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t := by sorry
