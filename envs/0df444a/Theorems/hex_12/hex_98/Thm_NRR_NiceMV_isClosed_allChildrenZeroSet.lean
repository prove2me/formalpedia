-- Prove2me | Theorems.hex_12.hex_98.Thm_NRR_NiceMV_isClosed_allChildrenZeroSet
-- name    : NRR.NiceMV.isClosed_allChildrenZeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:55:33.938437+00:00
-- url     : https://prove2.me/theorems/1298ffd0-9ff7-5c7c-9e03-0dda1b21b169
-- title:
--   Nice MV: is Closed all Children Zero Set
-- statement:
--   **Closedness of the simultaneous child-zero set.** It is the finite intersection over `i` of
--   the coordinate zero sets, each closed as the zero set of a continuous coordinate evaluation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean#L89-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean#L89-L97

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

theorem NRR.NiceMV.isClosed_allChildrenZeroSet :
    IsClosed (φ.allChildrenZeroSet sites hA hn) := by sorry
