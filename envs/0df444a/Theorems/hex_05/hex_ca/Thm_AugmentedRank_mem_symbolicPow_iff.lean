-- Prove2me | Theorems.hex_05.hex_ca.Thm_AugmentedRank_mem_symbolicPow_iff
-- name    : AugmentedRank.mem_symbolicPow_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:33.706009+00:00
-- url     : https://prove2.me/theorems/05ca2abe-a27e-5264-80a6-21f853bb5134
-- title:
--   I^(t) is the monomial ideal of the exponent vectors described by SymbMem
-- statement:
--   `I^(t)` is the monomial ideal of the exponent vectors described by `SymbMem`.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Ideal.lean#L247-L260

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.mem_symbolicPow_iff {E : Finset (Finset (Fin n))} {t : ℕ} {f : MvPolynomial (Fin n) K} :
    f ∈ symbolicPow (sqfreeIdeal K E) t ↔ ∀ s ∈ f.support, SymbMem E t s := by sorry
