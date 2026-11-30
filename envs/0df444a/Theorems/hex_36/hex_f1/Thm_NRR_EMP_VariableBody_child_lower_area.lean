-- Prove2me | Theorems.hex_36.hex_f1.Thm_NRR_EMP_VariableBody_child_lower_area
-- name    : NRR.EMP.VariableBody.child_lower_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:16.176059+00:00
-- url     : https://prove2.me/theorems/36f18deb-d2c1-5769-9533-c4ccfe87d387
-- title:
--   Variable Body: child lower area
-- statement:
--   The Variable Body construction uses the child lower area property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L67-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L67-L70

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]

theorem NRR.EMP.VariableBody.child_lower_area
    (z : BodySpace K A × X) (i : Fin n) :
    A / (n : ℝ) ≤ (child sites hA hn z i).body.area := by sorry
