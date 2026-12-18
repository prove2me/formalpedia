-- Prove2me | Theorems.hex_07.hex_fe.Thm_WernerNondistill_corollary_10_1
-- name    : WernerNondistill.corollary_10_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:21.134272+00:00
-- url     : https://prove2.me/theorems/07fee763-97e5-54bb-9186-433266e81d92
-- title:
--   Corollary 10.1 — sharp Kronecker-sum bound $s_1(M)^2+s_2(M)^2\le\kappa_{m,n}(\|A\|_2^2+\|B\|_2^2)$, attained
-- statement:
--   Let $m,n\ge2$. For traceless $A\in M_m(\mathbb C)$, $B\in M_n(\mathbb C)$ and $M=A\otimes I_n+I_m\otimes B$,
--   $$s_1(M)^2+s_2(M)^2\le\kappa_{m,n}\big(\|A\|_2^2+\|B\|_2^2\big),\qquad\kappa_{m,n}=\begin{cases}2,&\frac1m+\frac1n\ge\frac12,\\3-\frac2m-\frac2n,&\frac1m+\frac1n<\frac12.\end{cases}$$
--   For every such $(m,n)$ the constant is attained: equality holds for some traceless $(A,B)\ne(0,0)$.
--
--   Differences from the source:
--   - reading: the constant κ_{m,n} is attained → equality for some traceless pair (A, B) ≠ (0, 0); reason: (0, 0) attains equality trivially and shows nothing; the proof's examples are nonzero
--   - encoding: A ∈ M_m(ℂ), B ∈ M_n(ℂ) → matrices indexed by Fin m, Fin n; reason: Lean convention
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 10.1, p. 19

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 10.1, p. 19: "(Sharp dimension-dependent Kronecker-sum bound). Assume `m, n ≥ 2`. For
traceless `A ∈ M_m(ℂ)` and `B ∈ M_n(ℂ)`, `s1(M)² + s2(M)² ≤ κ_{m,n}(‖A‖₂² + ‖B‖₂²)` (97), where
`κ_{m,n} = 2` if `1/m + 1/n ≥ 1/2` and `3 − 2/m − 2/n` if `1/m + 1/n < 1/2` (98). For every pair
`(m, n)`, the constant `κ_{m,n}` is attained." (`M = A ⊗ I_V + I_U ⊗ B`, Eq. (95).)

"Attained" is read with a nonzero pair `(A, B)` (the zero pair attains equality trivially).
-/

open Matrix

namespace WernerNondistill

/-- **Corollary 10.1.** For `m, n ≥ 2` and traceless `A ∈ M_m(ℂ)`, `B ∈ M_n(ℂ)`,
`s1(M)² + s2(M)² ≤ κ_{m,n}(‖A‖₂² + ‖B‖₂²)` with `M = A ⊗ I + I ⊗ B`, and equality holds for some
traceless `(A, B) ≠ (0, 0)`. -/
theorem corollary_10_1 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), A.trace = 0 → B.trace = 0 →
      kyFan2Sq (kronSum A B) ≤ kappa m n * (frobSq A + frobSq B)) ∧
    ∃ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), A.trace = 0 ∧ B.trace = 0 ∧
      (A ≠ 0 ∨ B ≠ 0) ∧ kyFan2Sq (kronSum A B) = kappa m n * (frobSq A + frobSq B) := by sorry

end WernerNondistill
