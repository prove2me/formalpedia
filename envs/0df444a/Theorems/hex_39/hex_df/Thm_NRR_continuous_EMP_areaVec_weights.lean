-- Prove2me | Theorems.hex_39.hex_df.Thm_NRR_continuous_EMP_areaVec_weights
-- name    : NRR.continuous_EMP_areaVec_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:05:01.860122+00:00
-- url     : https://prove2.me/theorems/39dfab45-3ab1-58e5-b845-1ef773cf16a7
-- title:
--   NRR: continuous EMP area Vec weights
-- statement:
--   **Fixed‑site weight‑continuity of the equal‑area area vector.** With sites `s` fixed and
--   pairwise distinct (`hs`), the vector‑valued map `w ↦ EMP.areaVec K s w` is continuous in the
--   weights. The injectivity hypothesis is necessary (see the module docstring).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeights.lean#L93-L96
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeights.lean#L93-L96

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.continuous_EMP_areaVec_weights
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (hs : Function.Injective s) :
    Continuous fun w : Fin n → ℝ => EMP.areaVec K s w := by sorry
