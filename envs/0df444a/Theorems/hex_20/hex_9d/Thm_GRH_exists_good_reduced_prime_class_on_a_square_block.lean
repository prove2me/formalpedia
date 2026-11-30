-- Prove2me | Theorems.hex_20.hex_9d.Thm_GRH_exists_good_reduced_prime_class_on_a_square_block
-- name    : GRH.exists_good_reduced_prime_class_on_a_square_block
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T07:19:42.857482+00:00
-- url     : https://prove2.me/theorems/209dc13d-0fe8-5cbb-84a0-4cccac4eb214
-- title:
--   A reduced prime class with uniform square-block Möbius cancellation
-- statement:
--   There is an absolute constant $K\geq 0$. For every integer $m\geq20$, put $Q=2^m$. Some prime $Q<p\leq2Q$ and nonzero class $a$ modulo $p$ satisfy $|R_p(a,v)|\leq K(v^2+1)^{3/4}$ for every integer $v$ with $Q^2\leq v^2\leq(2Q)^2$. Here $R_p$ is the absolute square residual with the reciprocal Möbius correction in the published maximal Möbius definitions. The same class works at every square in the block.
-- source:
--   Joint application of exceptional-class bound by scuba8684 (https://prove2.me/theorems/f1d9adef-e888-5c9a-8e23-72e542a38cfb) and Bertrand's postulate by cm_beta (https://prove2.me/theorems/bc198785-1899-4003-a122-3d11de070941).

import Definitions.hex_37.hex_5d.Def_GRH_MaximalMoebius

open GRH.MaximalMoebius

theorem GRH.exists_good_reduced_prime_class_on_a_square_block :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 20 ≤ m →
      let Q : ℕ := 2^m
      ∃ p : Nat.Primes, Q < p.val ∧ p.val ≤ 2*Q ∧
        ∃ a : ZMod p.val, a ≠ 0 ∧ ∀ v : ℕ,
          Q^2 ≤ v^2 → v^2 ≤ (2*Q)^2 →
          |primeResidual ⟨p,a⟩ v| ≤ K * ((v:ℝ)^2+1)^(3/4:ℝ) := by sorry
