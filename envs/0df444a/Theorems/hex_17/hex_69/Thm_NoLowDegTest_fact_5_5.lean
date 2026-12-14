-- Prove2me | Theorems.hex_17.hex_69.Thm_NoLowDegTest_fact_5_5
-- name    : NoLowDegTest.fact_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:35.399067+00:00
-- url     : https://prove2.me/theorems/1769956e-1fb8-5aaa-b03f-f3198727ef07
-- title:
--   Fact 5.5 — $h_d(A)=\dim\mathrm{span}\{E_a:a\in A\}$
-- statement:
--   Let $q$ be prime, $m,d\in\mathbb N$ and $A\subseteq\mathbb F_q^m$. Then $h_d(A)=\mathrm{rk}(\mathrm{punc}_A)=\dim\mathrm{span}\{E_a:a\in A\}$, where $E_a\in\mathcal P_{m,d,q}^*$ is evaluation at $a$.
--
--   Differences from the source:
--   - encoding: E_a, a functional on P_{m,d,q} → an element of Module.Dual (ZMod q) P_{m,d,q}; reason: the functional itself, not its coordinate column; dimensions agree
--   - generalization: the context of Section 5.1 (proof of Theorem 5.4, which assumes m ≥ 1 and, after the d = 0 case, 1 ≤ d ≤ m(q−1)) → every m and every d ∈ ℕ; reason: the identity rk(punc_A) = rk(punc_A^*) is linear algebra and holds for every d and m; the printed range is a special case
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Fact 5.5, p. 26

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Fact 5.5, arXiv:2608.00265v1, p. 26: `h_d(A) = dim span{E_a : a ∈ A}` for every `A ⊆ F_q^m`. -/
theorem fact_5_5 {m q : ℕ} [Fact q.Prime] (d : ℕ) (A : Set (Fin m → ZMod q)) :
    hdim m q d A = Module.finrank (ZMod q) (Submodule.span (ZMod q) (evalE m q d '' A)) := by sorry

end NoLowDegTest
