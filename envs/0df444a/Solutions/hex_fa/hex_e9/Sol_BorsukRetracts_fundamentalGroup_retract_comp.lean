-- Prove2me | solution 1 for BorsukRetracts.fundamentalGroup_retract_comp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:31:03.281358+00:00
-- url     : https://prove2.me/submissions/00df9654-e6c0-416a-8fbf-ebc72d6347db

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
namespace BorsukRetracts
theorem _root_.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(Y, X)) (r : C(X, Y)) (h : ∀ y, r (i y) = y) (y : Y) :
    (FundamentalGroup.mapOfEq r (h y)).comp (FundamentalGroup.map i y) = MonoidHom.id _ := by
  ext p
  rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply, MonoidHom.id_apply]
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    change (((Path.Homotopic.Quotient.mk γ).map i).map r).cast _ _ = _
    rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext t
    simp [h]
end BorsukRetracts
