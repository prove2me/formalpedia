-- Prove2me | Theorems.hex_3a.hex_da.Thm_TaoFinitaryISP_lemma3_i
-- name    : TaoFinitaryISP.lemma3_i
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:03:25.710869+00:00
-- url     : https://prove2.me/theorems/3ada9ef5-6925-5459-8775-6b0964eafee4
-- title:
--   Lemma 3 (i): every contraction is $F$-tight for some $F$
-- statement:
--   Every contraction $T$ of $\ell^2(\mathbf N)$ is $F$-tight for some growth function $F$: for all $N\ge1$ the row and column tails $\sum_{j\ge F(N)}|a_{ij}|^2$, $\sum_{i\ge F(N)}|a_{ij}|^2$ ($1\le i,j\le N$) are at most $1/N$.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Lemma 3 (i)

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem lemma3_i (T : L2 →L[ℂ] L2) (hT : ‖T‖ ≤ 1) :
    ∃ F : ℕ → ℕ, IsGrowthFunction F ∧ IsFTight F (coeff T) := by sorry

end TaoFinitaryISP
