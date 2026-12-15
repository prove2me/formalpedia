-- Prove2me | Theorems.hex_42.hex_04.Thm_Young_Hybrid_sum_primitive_theta_le
-- name    : Young.Hybrid.sum_primitive_theta_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.900822+00:00
-- url     : https://prove2.me/theorems/42042c61-1611-521b-826c-c68fa08efc57
-- title:
--   One modulus of the large sieve for the family chi*theta
-- statement:
--   One modulus $q$ coprime to $k$: $q \sum *_\chi  \sum _\theta  |\sum _n a_n \chi \theta (M+n)|^2 \le  (\varphi (q) \varphi (k)/k) \sum _{(b,q)=1} \sum _{s<k} |\sum _n a_n e((M+n)(b/q - s/k))|^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Discrete`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Discrete.lean#L217-L305

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Mathlib

open Finset ElliottHalberstam
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_primitive_theta_le {q k : ℕ} [NeZero q] [NeZero k] (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
        ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2 ≤
      q.totient * k.totient / k * ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by sorry
