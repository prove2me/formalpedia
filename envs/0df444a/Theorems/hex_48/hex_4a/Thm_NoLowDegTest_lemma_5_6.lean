-- Prove2me | Theorems.hex_48.hex_4a.Thm_NoLowDegTest_lemma_5_6
-- name    : NoLowDegTest.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:38.252665+00:00
-- url     : https://prove2.me/theorems/484ae287-1d37-56cb-8941-1caa5c8e356a
-- title:
--   Lemma 5.6 — $x\in\mathrm{cl}_d(A)\iff E_x\in\mathrm{span}\{E_a:a\in A\}$
-- statement:
--   Let $q$ be prime and $m,d\in\mathbb N$. For every $A\subseteq\mathbb F_q^m$ and every $x\in\mathbb F_q^m$, $x\in\mathrm{cl}_d(A)\iff E_x\in\mathrm{span}\{E_a:a\in A\}$.
--
--   Differences from the source:
--   - generalization: the context of Section 5.1 (proof of Theorem 5.4, which assumes m ≥ 1 and, after the d = 0 case, 1 ≤ d ≤ m(q−1)) → every m and every d ∈ ℕ; reason: the proof is linear algebra on P_{m,d,q} and uses no range of d or m; the printed range is a special case
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 5.6, p. 26

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 5.6, arXiv:2608.00265v1, p. 26: for every `A ⊆ F_q^m` and every `x ∈ F_q^m`,
`x ∈ cl_d(A) ⟺ E_x ∈ span{E_a : a ∈ A}`. -/
theorem lemma_5_6 {m q : ℕ} [Fact q.Prime] (d : ℕ) (A : Set (Fin m → ZMod q))
    (x : Fin m → ZMod q) :
    x ∈ clD m q d A ↔ evalE m q d x ∈ Submodule.span (ZMod q) (evalE m q d '' A) := by sorry

end NoLowDegTest
