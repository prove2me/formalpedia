-- Prove2me | Theorems.hex_1d.hex_d1.Thm_Young_Hybrid_card_primitive_prime_ge
-- name    : Young.Hybrid.card_primitive_prime_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.329532+00:00
-- url     : https://prove2.me/theorems/1dd12680-babd-566c-a0bd-21ac772a33ad
-- title:
--   At least p-2 primitive characters modulo a prime p
-- statement:
--   There are at least $p - 2$ primitive characters mod a prime $p$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Characters`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Characters.lean#L123-L140

import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

open Finset
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.card_primitive_prime_ge {p : ℕ} (hp : p.Prime) :
    (p : ℝ) - 2 ≤ ((univ : Finset (DirichletCharacter ℂ p)).filter (·.IsPrimitive)).card := by sorry
