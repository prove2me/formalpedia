-- Prove2me | Theorems.hex_1d.hex_69.Thm_NRR_Geometry_ConvexBody_supportFunction_continuous_family_eval
-- name    : NRR.Geometry.ConvexBody.supportFunction_continuous_family_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:24:34.803613+00:00
-- url     : https://prove2.me/theorems/1d697d85-42e3-5a1f-a23d-6cbb25f0cd8f
-- title:
--   Convex Body: support Function continuous family eval
-- statement:
--   **Evaluation.** Unfolding the predicate: joint continuity of `(t, u) ↦ h_{K_t}(u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L116-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L116-L119

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.ConvexBody.supportFunction_continuous_family_eval
    {K : α → ConvexBody E} (hK : SupportFunctionContinuousFamily K) :
    Continuous fun p : α × E => supportFunction (K p.1) p.2 := by sorry
