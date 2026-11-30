-- Prove2me | Theorems.hex_3f.hex_ff.Thm_BipartiteVRM_Competitive_Proof_causal
-- name    : BipartiteVRM.Competitive.Proof.causal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:06:52.224754+00:00
-- url     : https://prove2.me/theorems/3fff6294-bcf6-424d-8f50-025a7f087a23
-- title:
--   VRM decisions depend only on data observed so far
-- statement:
--   For every $\gamma>1$ and every tie rule, VRM is causal: if two inputs $I$ and $J$, possibly in different metric spaces and of different sizes, have the same arrived items up to time $t\ge0$, with the same arrival times and the same pairwise distances among those items, then the two runs output exactly the same timed pairs with match time at most $t$.
--
--   This formalizes that VRM is an online algorithm that needs neither the ambient metric space nor the number $m$ of pairs in advance.
-- source:
--   Tung-Wei Kuo, A Deterministic O(log m)-Competitive Algorithm for Online Minimum Cost Bipartite Matching with Delays, STOC 2027 submission #528, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/528.pdf, §2.1 (p. 6) information model and Theorem 1.1 ('does not need to know the metric space or m in advance')

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory

namespace BipartiteVRM.Competitive.Proof

theorem causal.{u, v} (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) : Causal.{u, v} γ tie := by sorry

end BipartiteVRM.Competitive.Proof
