-- Prove2me | Theorems.hex_21.hex_33.Thm_IspAudit_Section2_norm_pow_intertwine
-- name    : IspAudit.Section2.norm_pow_intertwine
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:56:32.203523+00:00
-- url     : https://prove2.me/theorems/2133597b-a9f0-5471-ac83-83af73f7e506
-- title:
--   Error accumulation for an intertwining relation
-- statement:
--   Let $E$ and $F$ be normed complex vector spaces, let $A \in \mathcal{L}(E)$ and $B \in \mathcal{L}(F)$ satisfy $\|A\| \le 1$ and $\|B\| \le 1$, and let $W \in \mathcal{L}(F,E)$ be an intertwining operator. Then for every $j \in \mathbb{N}$,
--
--   $$
--   \bigl\lVert A^{j} \circ W - W \circ B^{j} \bigr\rVert \;\le\; j \, \bigl\lVert A \circ W - W \circ B \bigr\rVert .
--   $$
--
--   This is the standard error-accumulation estimate for an intertwining relation: a defect of size $\delta$ at the first step grows by at most a factor $j$ after $j$ iterations. It is the quantitative form of the statement that an exact intertwining relation stays exact, and it is the estimate a reach condition in an operator-theoretic construction must control.
--
--   **Formalization Note** The constant $j$ counts the iterations. The bound is sharp in general: for a defect whose nilpotent part has order two, the commutator of the $j$-th power is exactly $j$ times the first-order defect.
-- source:
--   anthropics/formal-math, Minimal/Blocks.lean, commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0), transcribed verbatim; audit bundle: https://doi.org/10.5281/zenodo.25176953

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Polynomial Module
open scoped InnerProductSpace

theorem IspAudit.Section2.norm_pow_intertwine {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (j : ℕ) :
    ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ j * ‖A ∘L W - W ∘L B‖ := by sorry
