-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_child
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:49:00.091137+00:00
-- url     : https://prove2.me/submissions/a36d37ae-3a0f-4a30-81ee-f8fbeca8ac7b

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
import Theorems.hex_4e.hex_94.Thm_NRR_EMP_VariableBody_continuous_canonicalCell


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
namespace NRR.EMP.VariableBody
theorem _root_.solution (i : Fin n) :
    Continuous fun z : BodySpace K A × X =>
      child sites hA hn z i :=
  (continuous_canonicalCell sites hA hn i).subtype_mk _
end NRR.EMP.VariableBody
