-- Prove2me | Theorems.hex_39.hex_de.Thm_JencovaRuskai_theorem_2
-- name    : JencovaRuskai.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:56.871318+00:00
-- url     : https://prove2.me/theorems/39de48f8-cf51-54d1-9ac2-da7878d75f20
-- title:
--   Theorem 2: $J_p(K,A,B)$ is jointly convex in $(A,B)$
-- statement:
--   For every $K\in M_d$ and every $p\in(0,2]$, the function $(A,B)\mapsto J_p(K,A,B)$ of Eqs. (6)-(7) is jointly convex on the convex set of pairs of positive definite $d\times d$ matrices.
--
--   Differences from the source:
--   - reading: Theorem 2 ("the function J_p(K, A, B) defined in (6)") with no range of p, J_p defined by (6)-(7) for p ∈ (0, 2] → every p ∈ (0, 2]; reason: J_p is defined for p ∈ (0, 2] (p. 5); "we will henceforth concentrate on p ∈ (0, 2)" (p. 7) concerns the equality theory
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: jointly convex (concave) in A, B → ConvexOn ℝ (ConcaveOn ℝ) on the convex set of pairs of positive definite matrices; reason: the standing meaning of joint convexity (Section 1.2, p. 4)
--   - encoding: J_p(K, A, B) defined by Eq. (6) → Jp p K A B, the explicit form Eq. (7); reason: Eq. (7) is the paper's own evaluation of (6) on positive definite pairs, for p ∈ (0, 2]
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 2, p. 7

import Mathlib
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 2, p. 7 (PDF 32). For every `K ∈ M_d` and every `p ∈ (0, 2]`,
the function `(A, B) ↦ J_p(K, A, B)` of Eqs. (6)-(7) is jointly convex on the convex set of
pairs of positive definite matrices. -/
theorem theorem_2 {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (K : Matrix n n ℂ) (p : ℝ)
    (hp0 : 0 < p) (hp2 : p ≤ 2) :
    ConvexOn ℝ {x : Matrix n n ℂ × Matrix n n ℂ | x.1.PosDef ∧ x.2.PosDef}
      (fun x => Jp p K x.1 x.2) := by sorry

end JencovaRuskai
