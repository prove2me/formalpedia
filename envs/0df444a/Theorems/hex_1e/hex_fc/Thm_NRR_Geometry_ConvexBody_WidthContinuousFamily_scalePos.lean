-- Prove2me | Theorems.hex_1e.hex_fc.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_scalePos
-- name    : NRR.Geometry.ConvexBody.WidthContinuousFamily.scalePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:35.52639+00:00
-- url     : https://prove2.me/theorems/1efc3728-f0c0-56a6-956d-88e064787723
-- title:
--   Width Continuous Family: scale Pos
-- statement:
--   **Positively scaled family.** Scaling a continuous family by a continuous positive function
--   keeps it a width continuous family, using `w_{rK}(u) = r · w_K(u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L101-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L101-L107

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Theorems.hex_e3.hex_e0.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_scalePos

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.ConvexBody.WidthContinuousFamily.scalePos
    {K : α → ConvexBody E} (hK : WidthContinuousFamily K)
    (r : α → ℝ) (hr : ∀ t, 0 < r t) (hrc : Continuous r) :
    WidthContinuousFamily (fun t => (K t).scalePos (r t) (hr t)) := by sorry
