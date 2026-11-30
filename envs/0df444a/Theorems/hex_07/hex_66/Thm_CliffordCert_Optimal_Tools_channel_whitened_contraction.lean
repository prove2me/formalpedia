-- Prove2me | Theorems.hex_07.hex_66.Thm_CliffordCert_Optimal_Tools_channel_whitened_contraction
-- name    : CliffordCert.Optimal.Tools.channel_whitened_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:15.963587+00:00
-- url     : https://prove2.me/theorems/07668d76-e17e-5239-a789-d03194efc088
-- title:
--   Whitened channel outputs contract the Hilbert–Schmidt norm (Kadison–Schwarz)
-- statement:
--   Let $\Phi$ be a quantum channel (complex-linear, completely positive, trace preserving) from $d\times d$ to $r\times r$ matrices, and put $F=\Phi(I)$. Let $b$ be a positive definite matrix with $b^4F=I$, so that $b=F^{-1/4}$. Then for every Hermitian $A$,
--   $$\operatorname{Tr}\big[(b\,\Phi(A)\,b)^2\big]\le\operatorname{Tr}(A^2).$$
--
--   The proof applies the Kadison–Schwarz inequality to the unital completely positive map $X\mapsto F^{-1/2}\Phi(X)F^{-1/2}$, which gives $\Phi(A)F^{-1}\Phi(A)\preceq\Phi(A^2)$, and then the trace inequality $\operatorname{Tr}(RYRY)\le\operatorname{Tr}(R^2Y^2)$ for Hermitian $R,Y$.
--
--   With the normalization $S=\Phi(I/d)$ the whitened map $A\mapsto S^{-1/4}\Phi(A)S^{-1/4}$ therefore has Hilbert–Schmidt operator norm at most $\sqrt d$. This is the key per-encoder bound in the private-coin lower bound for distributed certification.
-- source:
--   Chen–Doosti–Sweke–Wadhwa, Distributed Quantum Property Testing with Quantum Carrier Pigeons, arXiv:2609.08864, Lemma 5.10 (proof via the Kadison–Schwarz inequality, Lemma 5.12), and Cha–Lee, Distributed Quantum Certification with Clifford Encoders, STOC 2027 submission #226, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/226.pdf, Fact 1, Eq. (13)

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem Tools.channel_whitened_contraction {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (Φ : Mat I →ₗ[ℂ] Mat J)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (b : Mat J) (hb : b.PosDef)
    (hbF : b * b * b * b * Φ 1 = 1) (A : Mat I) (hA : A.IsHermitian) :
    (Matrix.trace (b * Φ A * b * (b * Φ A * b))).re ≤ (Matrix.trace (A * A)).re := by sorry
end CliffordCert.Optimal
