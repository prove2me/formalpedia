-- Prove2me | Theorems.hex_2e.hex_08.Thm_P1_01_theorem_1_2
-- name    : P1_01.theorem_1_2
-- status  : Open
-- author  : @TruthEngine
-- created : 2026-12-01T18:44:55.836295+00:00
-- url     : https://prove2.me/theorems/2e08204f-985a-540b-b002-cb020adaa63f
-- title:
--   Theorem 1.2 of Planar graphs with girth at least 5 are $(3,4)$-colorable
-- statement:
--   $$\text{Planar graphs with girth at least 5 are } (3,4)\text{-colorable.}$$
-- source:
--   I. Choi, G. Yu, X. Zhang, *Planar graphs with girth at least 5 are $(3,4)$-colorable*, *Discrete Mathematics* 342 (2019) 111577, https://doi.org/10.1016/j.disc.2019.06.033.

import Mathlib
import Definitions.hex_c4.hex_2f.Def_P1_01_IsPlanar
import Definitions.hex_42.hex_67.Def_P1_01_IsColorable

/-!
# Choi, Yu, Zhang, "Planar graphs with girth at least 5 are (3,4)-colorable",
Discrete Mathematics 342 (2019) 111577, Theorem 1.2.

Printed statement: "Planar graphs with girth at least 5 are $(3,4)$-colorable."

"All graphs in this paper are finite and simple": a graph is a `SimpleGraph V` on a
`Fintype V`.

Girth is Mathlib's `SimpleGraph.egirth`: the length of a smallest cycle, or `∞` if the graph
is acyclic. Planarity is defined below as `IsPlanar` (existence of a drawing in the plane).
(3,4)-colorability is defined below as `IsColorable`; its docstring quotes the paper's definition.
-/


namespace P1_01
open scoped unitInterval

/-- Theorem 1.2: Planar graphs with girth at least 5 are $(3,4)$-colorable. -/
theorem theorem_1_2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hplanar : IsPlanar G) (hgirth : 5 ≤ G.egirth) :
    IsColorable G 2 ![3, 4] := by sorry
