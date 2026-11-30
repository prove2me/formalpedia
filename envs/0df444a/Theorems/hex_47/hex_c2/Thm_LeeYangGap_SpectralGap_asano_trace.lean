-- Prove2me | Theorems.hex_47.hex_c2.Thm_LeeYangGap_SpectralGap_asano_trace
-- name    : LeeYangGap.SpectralGap.asano_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:41.166831+00:00
-- url     : https://prove2.me/theorems/47c258e5-72b1-4b57-95b8-862872912276
-- title:
--   Weighted trace of a Lee–Yang operator is nonzero
-- statement:
--   Let $K$ be an $n$-qubit Lee–Yang operator, i.e. its generating polynomial $G_K(z,w)=\sum_{x,x'}K_{xx'}z^xw^{x'}$ has no zero on the open unit polydisc in all $2n$ variables. Then for every $y$ with $|y_i|<1$ for all $i$,
--   $$\operatorname{Tr}\big(D(y)\,K\big)=\sum_x K_{xx}\,y^x\neq0,$$
--   where $D(y)$ is the diagonal operator with entries $y^x=\prod_i y_i^{x_i}$.
--
--   This closes the cyclic trace in the zero-freeness proof of the Trotterized partition function (Lemma 2).
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 2 (closing the trace by Asano contraction)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem asano_trace {n : ℕ} (K : QOp n) (hK : IsLY K)
    (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) : Matrix.trace (diagWeight y * K) ≠ 0 := by sorry
end LeeYangGap.SpectralGap
