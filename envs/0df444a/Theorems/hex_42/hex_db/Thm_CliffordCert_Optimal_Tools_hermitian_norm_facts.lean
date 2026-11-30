-- Prove2me | Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts
-- name    : CliffordCert.Optimal.Tools.hermitian_norm_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:39.635158+00:00
-- url     : https://prove2.me/theorems/42db0d5f-97ad-58e1-87a0-7464ccde30d6
-- title:
--   Spectral formulas for the trace and Hilbert–Schmidt norms of a Hermitian matrix
-- statement:
--   Let $X$ be a Hermitian matrix of size $d$ with eigenvalues $\lambda_1,\dots,\lambda_d$ (listed with multiplicity). Then
--
--   1. the trace norm satisfies $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}=\sum_i|\lambda_i|$;
--   2. the squared Hilbert–Schmidt norm satisfies $\|X\|_2^2=\operatorname{Tr}(X^\dagger X)=\sum_i\lambda_i^2$;
--   3. $\|X\|_1\le\sqrt d\,\|X\|_2$;
--   4. if $t$ is a real number with $|\langle v,Xv\rangle|\le t\,\|v\|^2$ for every vector $v\in\mathbb C^d$, then every eigenvalue satisfies $|\lambda_i|\le t$, one has
--   $$\|X\|_2^2\le t\,\|X\|_1,$$
--   and $tI+X$ is positive semidefinite.
--
--   These are the spectral identities and the first two inequalities of Fact 1 in the form used by the certification analysis: item 3 converts a trace-norm separation into a Hilbert–Schmidt separation, and item 4 (a quadratic-form version of $\|X\|_2^2\le\|X\|_\infty\|X\|_1$) certifies both positivity and trace-norm separation of perturbed states.
--
--   **Formalization Note** The index type is an arbitrary finite type; eigenvalues are those of Mathlib's spectral theorem for Hermitian matrices, and the trace norm is `WildeQIT.traceNorm`, defined through the continuous-functional-calculus square root.
-- source:
--   Cha–Lee, Distributed Quantum Certification with Clifford Encoders, STOC 2027 submission #226, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/226.pdf, Section A (preliminaries: $\|X\|_1=\sum_j|\lambda_j|$, $\|X\|_2^2=\sum_j\lambda_j^2$) and Fact 1, Eq. (11)

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem Tools.hermitian_norm_facts {I : Type} [Fintype I] [DecidableEq I]
    (X : Mat I) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| ∧
    hsSq X = ∑ i, (hX.eigenvalues i) ^ 2 ∧
    WildeQIT.traceNorm X ≤ Real.sqrt (Fintype.card I) * hsNorm X ∧
    ∀ t : ℝ, (∀ v : I → ℂ, |(star v ⬝ᵥ (X *ᵥ v)).re| ≤ t * (star v ⬝ᵥ v).re) →
      (∀ i, |hX.eigenvalues i| ≤ t) ∧ hsSq X ≤ t * WildeQIT.traceNorm X ∧
      ((t : ℂ) • (1 : Mat I) + X).PosSemidef := by sorry
end CliffordCert.Optimal
