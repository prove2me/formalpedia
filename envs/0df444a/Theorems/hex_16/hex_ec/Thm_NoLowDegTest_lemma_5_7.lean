-- Prove2me | Theorems.hex_16.hex_ec.Thm_NoLowDegTest_lemma_5_7
-- name    : NoLowDegTest.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:08.524487+00:00
-- url     : https://prove2.me/theorems/16ec6241-b33d-59f9-8514-23fe9d035743
-- title:
--   Lemma 5.7 — $I_d(\mathrm{cl}_d(A))=I_d(A)$ and $h_d(\mathrm{cl}_d(A))=h_d(A)$
-- statement:
--   Let $q$ be prime and $m,d\in\mathbb N$. For every $A\subseteq\mathbb F_q^m$, $I_d(\mathrm{cl}_d(A))=I_d(A)$, and therefore $h_d(\mathrm{cl}_d(A))=h_d(A)$.
--
--   Differences from the source:
--   - generalization: the context of Section 5.1 (proof of Theorem 5.4, which assumes m ≥ 1 and, after the d = 0 case, 1 ≤ d ≤ m(q−1)) → every m and every d ∈ ℕ; reason: the proof uses only A ⊆ cl_d(A) and the definition of cl_d; no range of d or m; the printed range is a special case
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 5.7, p. 26

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 5.7, arXiv:2608.00265v1, p. 26: for every `A ⊆ F_q^m`, `I_d(cl_d(A)) = I_d(A)`, and
therefore `h_d(cl_d(A)) = h_d(A)`. -/
theorem lemma_5_7 {m q : ℕ} [Fact q.Prime] (d : ℕ) (A : Set (Fin m → ZMod q)) :
    vanIdeal m q d (clD m q d A) = vanIdeal m q d A ∧ hdim m q d (clD m q d A) = hdim m q d A := by sorry

end NoLowDegTest
