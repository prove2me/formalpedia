-- Prove2me | Theorems.hex_30.hex_1c.Thm_UnaryParityLifting_Exact_Aux_conical_polynomial_basics
-- name    : UnaryParityLifting.Exact.Aux.conical_polynomial_basics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:15.552171+00:00
-- url     : https://prove2.me/theorems/301c3158-2f4b-4155-90c3-d24077c41d63
-- title:
--   Basic properties of a conical representation
-- statement:
--   Let $J=\sum_t\alpha_t\,t$ be a conical junta, given by nonnegative coefficients $\alpha_t$ indexed by distinct terms $t$. Then:
--
--   1. the polynomial $\sum_t\alpha_t t$ is multilinear;
--   2. if every term with $\alpha_t\neq0$ has degree at most $R$, the polynomial has total degree at most $R$;
--   3. for every $x\in\{0,1\}^V$ the polynomial evaluates to the value $J(x)=\sum_t\alpha_t t(x)$, and
--   $$0\le J(x)\le\sum_t\alpha_t .$$
--
--   Item 3 is inequality (2.5) of the source: since each term takes values in $\{0,1\}$, $\max_xJ(x)\le\sum_t\alpha_t$.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.7, inequality (2.5)

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

namespace UnaryParityLifting.Exact.Aux

theorem conical_polynomial_basics {V : Type*} [Fintype V] [DecidableEq V]
    (J : ConicalRepresentation V) :
    Multilinear J.polynomial ∧ (∀ R, J.DegreeLE R → J.polynomial.totalDegree ≤ R) ∧
    ∀ x : V → Bool, MvPolynomial.eval (fun v => realBit (x v)) J.polynomial = J.value x ∧
      0 ≤ J.value x ∧ J.value x ≤ J.mass := by sorry

end UnaryParityLifting.Exact.Aux
