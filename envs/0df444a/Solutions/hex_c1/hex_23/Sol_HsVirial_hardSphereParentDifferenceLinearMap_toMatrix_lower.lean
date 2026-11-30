-- Prove2me | solution 1 for HsVirial.hardSphereParentDifferenceLinearMap_toMatrix_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:27.633499+00:00
-- url     : https://prove2.me/submissions/294aec52-b52d-4182-a171-fcde1b90f540

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (ord : LinearOrder ι)
    (hlt : ∀ i p, parent i = some p → @LT.lt ι ord.toLT p i) :
    (LinearMap.toMatrix'
      (hardSphereParentDifferenceLinearMap parent)).BlockTriangular
        (⇑OrderDual.toDual) := by
  letI := ord
  intro i j hij
  change i < j at hij
  rw [LinearMap.toMatrix'_apply]
  cases hpi : parent i with
  | none =>
      simp [hardSphereParentDifferenceLinearMap, hpi, ne_of_gt hij]
  | some p =>
      have hp : p < i := hlt i p hpi
      simp [hardSphereParentDifferenceLinearMap, hpi,
        ne_of_gt hij, ne_of_lt (hp.trans hij)]
end HsVirial
