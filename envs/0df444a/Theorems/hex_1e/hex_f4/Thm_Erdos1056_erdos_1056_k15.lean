-- Prove2me | Theorems.hex_1e.hex_f4.Thm_Erdos1056_erdos_1056_k15
-- name    : Erdos1056.erdos_1056_k15
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:57.526301+00:00
-- url     : https://prove2.me/theorems/1ef41f89-cb95-517d-a86b-6056c08b5521
-- title:
--   Erdős Problem 1056 for k = 15
-- statement:
--   There is a prime $p$ and 15 consecutive intervals $I_1, \dots, I_{15}$ such that
--   $$\prod_{n \in I_i} n \equiv 1 \pmod p \qquad (1 \le i \le 15).$$
--   This is the statement `erdos_1056` of Formal Conjectures with $k = 15$: there are a prime $p$ and a strictly increasing $b : \mathrm{Fin}\,16 \to \mathbb N$ with `AllModProdEqualsOne p b`.
--
--   _Reference:_ Erdős Problem 1056 (Guy, *Unsolved Problems in Number Theory*, A15). Witness: $p = 34614961$, the value a(15) of OEIS A060427.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.erdos_1056_k15 :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (15 + 1) → ℕ) (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries := by sorry
