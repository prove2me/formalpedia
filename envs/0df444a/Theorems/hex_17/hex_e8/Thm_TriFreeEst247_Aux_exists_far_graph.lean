-- Prove2me | Theorems.hex_17.hex_e8.Thm_TriFreeEst247_Aux_exists_far_graph
-- name    : TriFreeEst247.Aux.exists_far_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:12:58.164381+00:00
-- url     : https://prove2.me/theorems/17e85530-f045-5779-8fb9-ae3680a636b6
-- title:
--   Graphs at distance close to $1/4$ from triangle-freeness exist
-- statement:
--   For every $\varepsilon<1/4$ there is $n\ge1$ and an $n$-vertex graph $G$ with
--
--   $$
--   \operatorname{dist}(G,\mathrm{TF})=\frac{1}{n^2}\min_{H\in\mathrm{TF}}|E(G)\mathbin{\triangle}E(H)|\ge\varepsilon .
--   $$
--
--   One can take $G=K_n$ for large $n$: by Mantel's theorem a triangle-free graph has at most $n^2/4$ edges, so $\operatorname{dist}(K_n,\mathrm{TF})\ge\binom n2/n^2-1/4=1/4-1/(2n)$.
--
--   This guarantees that every $\varepsilon$-tester with $\varepsilon<1/4$ must make at least one query.
-- source:
--   Shapira–Kushnir, Triangle-Freeness: Estimation Is as Easy as Testing (STOC 2027 #247), §1.1 distance definition p.2; used in Proposition 2.6. Mantel's theorem (Turán's theorem for K_3).

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel

open scoped ENNReal

namespace TriFreeEst247.Aux
open TriFreeEst247.Main

theorem exists_far_graph (ε : ℝ) (hε : ε < 1 / 4) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ G : Graph n, ε ≤ distance G := by sorry

end TriFreeEst247.Aux
