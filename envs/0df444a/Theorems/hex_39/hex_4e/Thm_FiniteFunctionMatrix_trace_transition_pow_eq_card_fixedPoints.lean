-- Prove2me | Theorems.hex_39.hex_4e.Thm_FiniteFunctionMatrix_trace_transition_pow_eq_card_fixedPoints
-- name    : FiniteFunctionMatrix.trace_transition_pow_eq_card_fixedPoints
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T16:24:46.171223+00:00
-- url     : https://prove2.me/theorems/394ea8e8-6012-5dbc-99d2-2c9bb81c390f
-- title:
--   The trace of a finite transition matrix counts fixed points of the iterate
-- statement:
--   Let $f:S\to S$ be a self-map of a finite set. Over any semiring $R$, define the matrix $P$ by $P_{ij}=1$ if $f(i)=j$ and $P_{ij}=0$ otherwise. For every $m\ge 0$,
--   $$
--   \operatorname{tr}(P^m)=\#\{i\in S:f^m(i)=i\},
--   $$
--   where $f^m$ denotes $m$-fold iteration and the cardinality is cast into $R$. No bijectivity hypothesis on $f$ is needed.
-- source:
--   Classical finite functional graph fixed-point trace identity, Lean handoff K6. The permutation special case is Mathlib, Matrix.trace_permutation.

import Mathlib

theorem FiniteFunctionMatrix.trace_transition_pow_eq_card_fixedPoints {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (f : ι → ι) (m : ℕ) :
    let P : Matrix ι ι R := fun i j => if f i = j then 1 else 0
    Matrix.trace (P ^ m) = ((Finset.univ.filter (fun i => f^[m] i = i)).card : R) := by sorry
