-- Prove2me | Theorems.hex_3c.hex_24.Thm_HumanVerification_CauchyCrofton_polySet_subset_halfspace
-- name    : HumanVerification.CauchyCrofton.polySet_subset_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:30:18.842411+00:00
-- url     : https://prove2.me/theorems/3c24fe5b-91ba-520c-82a7-e7cef78d05c1
-- title:
--   Cauchy Crofton: poly Set subset halfspace
-- statement:
--   The polygon lies in each edge half-plane.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L380-L387
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L380-L387

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.polySet_subset_halfspace (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (j : ℤ) :
    polySet K A ⊆ {x : Point2 | (inner ℝ x (nrm K A j) : ℝ) ≤ dd K A j} := by sorry
