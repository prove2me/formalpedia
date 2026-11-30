-- Prove2me | Theorems.hex_11.hex_dc.Thm_NRR_EMP_sum_equalAreaTarget
-- name    : NRR.EMP.sum_equalAreaTarget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:19:58.157356+00:00
-- url     : https://prove2.me/theorems/11dc2b0a-3a3d-5880-bea3-5d671b5613cd
-- title:
--   EMP: sum equal Area Target
-- statement:
--   **Total mass of the target vector.** The equal‑area target components sum to `K.area`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L70-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L70-L73

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.sum_equalAreaTarget
    (K : Geometry.ConvexBody Plane) (hn : 0 < n) :
    ∑ i : Fin n, EMP.equalAreaTarget K n i = K.area := by sorry
