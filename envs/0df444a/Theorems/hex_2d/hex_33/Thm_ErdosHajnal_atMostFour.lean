-- Prove2me | Theorems.hex_2d.hex_33.Thm_ErdosHajnal_atMostFour
-- name    : ErdosHajnal.atMostFour
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T20:46:34.067176+00:00
-- url     : https://prove2.me/theorems/2d3359bd-2212-5a5e-a817-6ea693c9ec94
-- title:
--   Erdős–Hajnal for graphs on at most four vertices
-- statement:
--   Every finite graph $H$ on at most four vertices has the Erdős–Hajnal property: there exists $c>0$ such that every finite graph with no induced copy of $H$ has a clique or an independent set of size at least $n^{c}$, where $n$ is the number of vertices. Erdős and Hajnal proved this in 1989.
-- source:
--   P. Erdős and A. Hajnal, Ramsey-type theorems, Discrete Appl. Math. 25 (1989), 37–52, https://doi.org/10.1016/0166-218X(89)90045-0. Recorded at https://www.erdosproblems.com/61: the conjecture is proved for every graph on at most four vertices.

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem atMostFour {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W ≤ 4) : ErdosHajnalConjectureFor H := by
  sorry

end ErdosHajnal
