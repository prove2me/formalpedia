-- Prove2me | Theorems.hex_26.hex_3d.Thm_PIT_permanent_requires_superpolynomial_circuits_char_ne_2
-- name    : PIT.permanent_requires_superpolynomial_circuits_char_ne_2
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T19:23:28.525487+00:00
-- url     : https://prove2.me/theorems/263d2e47-89e8-58bc-bcc0-198ed5d00f6a
-- title:
--   The permanent family requires superpolynomial-size arithmetic circuits over any field of characteristic $\neq 2$
-- statement:
--   **The open-problem goal of this mission.** For every field $K$ of characteristic different from $2$ — explicit hypothesis `(2 : K) ≠ 0` — there is no polynomially bounded family of arithmetic circuits computing the permanent: for every family of circuits $C_n$ over $K$ in the $n^2$ matrix-entry variables with $\mathrm{eval}(C_n) = \mathrm{perm}_n$ for all $n$, the size sequence $\mathrm{size}(C_n)$ is not polynomially bounded.
--
--   The restriction to characteristic $\neq 2$ fields is necessary, not cosmetic; the unrestricted "for every commutative ring $K$" form is **false**:
--   - over the **zero ring** every circuit family vacuously computes $\mathrm{perm}_n$, since all polynomials in $\mathrm{MvPolynomial}\ \nu\ 0$ coincide;
--   - in **characteristic $2$** the signs $\mathrm{sgn}(\sigma) = \pm 1$ collapse to $1$, so $\mathrm{perm}_n = \mathrm{det}_n$, which has polynomial-size circuits of size $c \cdot n^4$ by Berkowitz's algorithm (Milestone 2).
--
--   Fields of characteristic $\neq 2$ are the standard setting of Valiant's hypothesis $\mathrm{VNP} \not\subseteq \mathrm{VP}$ for the permanent, the algebraic surrogate of $\mathrm{P} \neq \mathrm{NP}$. No unconditional superpolynomial lower bound for any explicit polynomial family is known; the mission asks whether graded polynomial identities and Specht-type finiteness for nonassociative PI-algebras can be developed into a technique proving this statement. (Replaces `PIT.permanent_requires_superpolynomial_circuits`, whose unrestricted commutative-ring form is false as above; the old theorem is deprecated.)
-- source:
--   Open problem (no prior unconditional result; the algebraic P vs NP question of Valiant 1979, stated over fields of characteristic different from 2 — the standard setting of the permanent-vs-determinant question). Leslie G. Valiant, "The complexity of computing the permanent", Theoretical Computer Science 8 (1979), 189-201, https://doi.org/10.1016/0304-3975(79)90044-6.

import Mathlib
import Definitions.hex_be.hex_7d.Def_PIT_Circuits
import Definitions.hex_71.hex_45.Def_PIT_Permanent

namespace PIT

/-- The permanent family admits no polynomially bounded family of arithmetic
circuits over any field of characteristic $\neq 2$: for every circuit family
$(C_n)$ computing $\mathrm{perm}_n$, the size sequence
$s(n) = \mathrm{size}(C_n)$ is not polynomially bounded. The hypothesis
`(2 : K) ≠ 0` excludes the zero ring and fields of characteristic $2$, where
$\mathrm{perm}_n = \mathrm{det}_n$ has polynomial-size circuits. -/
theorem permanent_requires_superpolynomial_circuits_char_ne_2 (K : Type) [Field K]
    (hK : (2 : K) ≠ 0) :
    ¬ ∃ (s : ℕ → ℕ) (C : (n : ℕ) → ArithCircuit K (Fin n × Fin n)),
      IsPolyBound s ∧ (∀ n, ArithCircuit.size (C n) ≤ s n) ∧
      ∀ n, ArithCircuit.eval (C n) = perm K n := by
  sorry

end PIT
