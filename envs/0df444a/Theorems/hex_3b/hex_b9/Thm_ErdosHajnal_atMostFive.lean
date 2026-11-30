-- Prove2me | Theorems.hex_3b.hex_b9.Thm_ErdosHajnal_atMostFive
-- name    : ErdosHajnal.atMostFive
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T21:05:25.699628+00:00
-- url     : https://prove2.me/theorems/3bb98808-d5d1-546e-bff7-3251d6841a2a
-- title:
--   Erdős–Hajnal for graphs on at most five vertices
-- statement:
--   Every finite graph on at most five vertices has the Erdős–Hajnal property. As recorded on Erdős Problem 61, this follows from the four-vertex case, the bull, the five-cycle, the five-vertex path, and the theorem of Alon, Pach, and Solymosi that the property is closed under vertex substitution.
-- source:
--   https://www.erdosproblems.com/61. The page records that closure under substitution (N. Alon, J. Pach, and J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155–170, https://doi.org/10.1007/s004930170001), together with the results for graphs on at most four vertices, the bull, $C_5$, and $P_5$, yields the conjecture for every graph on at most five vertices.

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem atMostFive {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W ≤ 5) : ErdosHajnalConjectureFor H := by
  sorry

end ErdosHajnal
