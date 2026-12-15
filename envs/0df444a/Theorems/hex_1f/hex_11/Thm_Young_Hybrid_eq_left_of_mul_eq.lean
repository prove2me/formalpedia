-- Prove2me | Theorems.hex_1f.hex_11.Thm_Young_Hybrid_eq_left_of_mul_eq
-- name    : Young.Hybrid.eq_left_of_mul_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:56.940872+00:00
-- url     : https://prove2.me/theorems/1f1126f6-d752-5cc6-9de3-bf5b7b5fc510
-- title:
--   The values chi(n)psi(n) determine chi
-- statement:
--   The values $\chi (n) \psi (n)$ determine $\chi $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Characters`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Characters.lean#L96-L108

import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.eq_left_of_mul_eq {q p : ℕ} [NeZero q] (hqp : Nat.Coprime q p)
    {χ χ' : DirichletCharacter ℂ q} {ψ ψ' : DirichletCharacter ℂ p}
    (h : ∀ n : ℕ, χ n * ψ n = χ' n * ψ' n) : χ = χ' := by sorry
