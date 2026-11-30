-- Prove2me | Theorems.hex_13.hex_1f.Thm_TriFreeEst247_Aux_removal_from_tester
-- name    : TriFreeEst247.Aux.removal_from_tester
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:12:55.085388+00:00
-- url     : https://prove2.me/theorems/131f1950-dbaa-5980-b2f5-ae8ca94638c5
-- title:
--   A $k$-query triangle-freeness tester yields removal bound $O((k+1)^6)$
-- statement:
--   There is an absolute constant $C>0$ with the following property. Let $\varepsilon>0$ and suppose a randomized adjacency-query algorithm making at most $k$ queries on every input is an $\varepsilon$-tester for triangle-freeness (it accepts every triangle-free graph and rejects every graph at distance at least $\varepsilon$ from triangle-freeness, each with probability at least $2/3$, for every order $n\ge1$). Then every $n$-vertex graph $G$ with $\operatorname{dist}(G,\mathrm{TF})\ge\varepsilon$ contains at least
--
--   $$
--   \frac{n^3}{C\,(k+1)^6}
--   $$
--
--   triangles; that is, $C(k+1)^6$ is a removal bound for $\varepsilon$.
--
--   This is the upper half of Proposition 2.6. The argument converts the tester into a canonical tester on $2k$ random vertices and compares an $\varepsilon$-far graph with few triangles against a random blow-up of its restriction to $O(k^2)$ random vertices, which is triangle-free with constant probability.
-- source:
--   Shapira–Kushnir, Triangle-Freeness: Estimation Is as Easy as Testing (STOC 2027 #247), Proposition 2.6 (upper bound R ≤ C T^6), pp.14–15; Goldreich–Trevisan canonical testers [13].

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel

open scoped ENNReal

namespace TriFreeEst247.Aux
open TriFreeEst247.Main

theorem removal_from_tester :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ (k : ℕ) (A : GraphAlgorithm Bool),
      hasQueryBound A k → isTester ε A → isRemovalBound ε (C * ((k : ℝ) + 1) ^ 6) := by sorry

end TriFreeEst247.Aux
