-- Prove2me | Theorems.hex_22.hex_ae.Thm_HumanVerification_CauchyCrofton_exists_supporting_direction
-- name    : HumanVerification.CauchyCrofton.exists_supporting_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:33.309368+00:00
-- url     : https://prove2.me/theorems/22aef3f9-d0c6-5312-af57-1ad8afd842e8
-- title:
--   Cauchy Crofton: exists supporting direction
-- statement:
--   A supporting direction at a boundary point of a convex body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/HausdorffMonotonicity.lean#L23-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/HausdorffMonotonicity.lean#L23-L79

import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.exists_supporting_direction (K : Body) {x : Point2} (hx : x ∈ frontier (K : Set Point2)) :
    ∃ n : Point2, n ≠ 0 ∧ ∀ y ∈ (K : Set Point2), (inner ℝ y n : ℝ) ≤ (inner ℝ x n : ℝ) := by sorry
