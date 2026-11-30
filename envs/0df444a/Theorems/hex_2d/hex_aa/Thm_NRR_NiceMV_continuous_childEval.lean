-- Prove2me | Theorems.hex_2d.hex_aa.Thm_NRR_NiceMV_continuous_childEval
-- name    : NRR.NiceMV.continuous_childEval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:55:43.341825+00:00
-- url     : https://prove2.me/theorems/2daa70f0-21c9-533c-a5d1-5b55da269948
-- title:
--   Nice MV: continuous child Eval
-- statement:
--   **Continuity of a child evaluation coordinate.** The child depends continuously on `(C, x)` via
--   `EMP.VariableBody.continuous_child`, the interval coordinate is continuous, and `φ.continuous_eval`
--   composes the two.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean#L53-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean#L53-L59

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_89.hex_93.Def_NRR_Multivalued_ChildEvaluation
set_option autoImplicit true
open NRR.Geometry
open NRR
open NRR.NiceMV
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable (sites : EMP.VariableBody.SiteFamily X n)
variable (hA : 0 < A) (hn : 0 < n)
variable (φ : NiceMV (BodySpace K (A / (n : ℝ))))

theorem NRR.NiceMV.continuous_childEval
    (i : Fin n) :
    Continuous fun z : (BodySpace K A × X) × SignedInterval =>
      φ.childEval sites hA hn z i := by sorry
