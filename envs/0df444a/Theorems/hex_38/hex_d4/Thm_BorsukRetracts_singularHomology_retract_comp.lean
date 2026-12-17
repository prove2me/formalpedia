-- Prove2me | Theorems.hex_38.hex_d4.Thm_BorsukRetracts_singularHomology_retract_comp
-- name    : BorsukRetracts.singularHomology_retract_comp
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:59:30.650207+00:00
-- url     : https://prove2.me/theorems/38d4182e-d063-5cf6-b75d-acb02d38fcc4
-- title:
--   Singular homology splitting under retractions
-- statement:
--   If $i : Y \to X$ and $r : X \to Y$ in $\mathbf{Top}$ satisfy $r \circ i = \mathrm{id}_Y$, then for every $n \ge 0$ the induced integral singular homology maps satisfy $H_n(r) \circ H_n(i) = \mathrm{id}_{H_n(Y; \mathbb{Z})}$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter II.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
open CategoryTheory
universe u v

namespace BorsukRetracts
theorem singularHomology_retract_comp {X Y : TopCat.{u}}
    (i : Y ⟶ X) (r : X ⟶ Y) (h : i ≫ r = 𝟙 Y) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} n).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).map i ≫
      ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} n).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).map r =
      𝟙 _ := by
  sorry
end BorsukRetracts
