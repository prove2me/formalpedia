-- Prove2me | Theorems.hex_45.hex_01.Thm_LoeffenRenaud2010_lemma21
-- name    : LoeffenRenaud2010.lemma21
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:06:04.284842+00:00
-- url     : https://prove2.me/theorems/4501e451-4861-50bb-9586-b65b4ebf6601
-- title:
--   Lemma 2.1: log-convex discrete renewal sequence
-- statement:
--   Let $(f_n)_{n\ge1}$ be a nonnegative log-convex sequence, so $f_n\ge0$ and $f_{n+1}^2\le f_nf_{n+2}$ for every $n\ge1$, with $f_0=0$. Let $(u_n)_{n\ge0}$ satisfy $u_0=1$ and $u_n=\sum_{k=1}^n u_{n-k}f_k$ for $n\ge1$. Then $u_n\ge0$ and $u_{n+1}^2\le u_nu_{n+2}$ for every $n\ge0$.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 9.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.lemma21
    (f u : ℕ → ℝ) (h0 : f 0 = 0)
    (hf : LoeffenRenaud2010.LogConvexSeq f 1)
    (hu0 : u 0 = 1)
    (hu : ∀ n : ℕ, 0 < n →
      u n = ∑ k ∈ Finset.Icc 1 n, u (n-k) * f k) :
    LoeffenRenaud2010.LogConvexSeq u 0 := by sorry
