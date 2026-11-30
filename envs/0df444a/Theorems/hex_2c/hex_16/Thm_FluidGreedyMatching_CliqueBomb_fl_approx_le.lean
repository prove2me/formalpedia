-- Prove2me | Theorems.hex_2c.hex_16.Thm_FluidGreedyMatching_CliqueBomb_fl_approx_le
-- name    : FluidGreedyMatching.CliqueBomb.fl_approx_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:26.832118+00:00
-- url     : https://prove2.me/theorems/2c164bb0-1a1f-54ca-8a7a-3ba00b6d1077
-- title:
--   The approximation ratio is at most the ratio of any graph
-- statement:
--   Let $G$ be a finite simple graph on any finite vertex type with $\nu(G)>0$. Then the approximation ratio of MRG,
--   $$\inf\Big\{\frac{\mathbb E|M_{\rm MRG}(H)|}{\nu(H)}:\ H \text{ a simple graph on }\{0,\dots,N-1\},\ \nu(H)>0\Big\},$$
--   is at most $\mathbb E|M_{\rm MRG}(G)|/\nu(G)$.
--
--   MRG and the matching number are invariant under relabeling of the vertices, so every finite graph is represented in the infimum.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Section 2 (definition of the approximation ratio), pp. 5-6

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_approx_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : 0 < matchingNumber G) : approximationRatio ≤ expectedRatio G := by sorry

end FluidGreedyMatching.CliqueBomb
