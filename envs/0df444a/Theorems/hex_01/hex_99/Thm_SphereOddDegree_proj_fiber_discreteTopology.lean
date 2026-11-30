-- Prove2me | Theorems.hex_01.hex_99.Thm_SphereOddDegree_proj_fiber_discreteTopology
-- name    : SphereOddDegree.proj_fiber_discreteTopology
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:53:34.680132+00:00
-- url     : https://prove2.me/theorems/0199a2f1-d86d-5fcd-ab70-a42f273c18d2
-- title:
--   Sphere Odd Degree: proj fiber discrete Topology
-- statement:
--   The fibers of the covering map `proj n` are discrete: each (two-element)
--   fiber `proj n ⁻¹' {q}` carries the discrete subspace topology. This is the
--   characteristic discreteness of fibers of a covering map; here it follows from
--   finiteness of the fiber in the Hausdorff sphere.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L188-L191
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L188-L191

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul

theorem SphereOddDegree.proj_fiber_discreteTopology {n : ℕ} (q : RP n) :
    DiscreteTopology (proj n ⁻¹' {q} : Set (Sphere n)) := by sorry
