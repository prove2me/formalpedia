-- Prove2me | Theorems.hex_21.hex_bd.Thm_ClassNumberFormula_ideal_count_norm_prime_pow_of_inert
-- name    : ClassNumberFormula.ideal_count_norm_prime_pow_of_inert
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:26:24.663269+00:00
-- url     : https://prove2.me/theorems/21bd0182-5f39-5eb2-8d35-ce38588d71ad
-- title:
--   Ideal count $p^k$ for an inert prime
-- statement:
--   Suppose a rational prime $p$ is inert in $\mathcal{O}_K$, so $p\mathcal{O}_K=\mathfrak{P}$ is prime of absolute norm $p^2$. Ideals of absolute norm $p^k$ exist only when $k$ is even (namely $\mathfrak{P}^{k/2}$), hence
--
--   $$
--   \#\{I:N(I)=p^k\}=
--   \begin{cases}
--   1 & \text{if $k$ is even},\\
--   0 & \text{if $k$ is odd}.
--   \end{cases}
--   $$
--
--   **Formalization Note** Counting leaf for the inert case of the local Euler factor.
-- source:
--   Neukirch, Algebraic Number Theory, Ch. I §8; unique factorization of ideals

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem ideal_count_norm_prime_pow_of_inert (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (k : ℕ)
    (𝔓 : Ideal (𝓞 K)) (hP : 𝔓.IsPrime) (hnorm : Ideal.absNorm 𝔓 = p ^ 2)
    (hfact : Ideal.span {(p : 𝓞 K)} = 𝔓) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) =
      (if Even k then (1 : ℂ) else 0) := by sorry

end ClassNumberFormula
