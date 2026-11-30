-- Prove2me | Theorems.hex_2b.hex_5b.Thm_NRR_EMP_VariableBody_normalizedWeight_abs_le
-- name    : NRR.EMP.VariableBody.normalizedWeight_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:33:11.331439+00:00
-- url     : https://prove2.me/theorems/2b5bd120-5736-5b8e-b5b6-d058fce3e346
-- title:
--   Variable Body: normalized Weight abs le
-- statement:
--   **Uniform coordinate bound for the canonical normalized weight.** Every coordinate of the
--   canonically selected normalized equal-area weight satisfies the explicit uniform bound.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L134-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L134-L141

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.normalizedWeight_abs_le
    (sites : SiteFamily X n)
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (x : X) (i : Fin n) :
    |normalizedWeight hA hn C (sites x) i| ≤ weightBound K sites := by sorry
