-- Prove2me | Theorems.hex_2e.hex_ae.Thm_HumanVerification_CauchyCrofton_vtx_mem
-- name    : HumanVerification.CauchyCrofton.vtx_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:55.218672+00:00
-- url     : https://prove2.me/theorems/2eae3b29-e240-407c-8c82-06de43616462
-- title:
--   Cauchy Crofton: vtx mem
-- statement:
--   The Cauchy Crofton construction uses the vtx mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L201-L202
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L201-L202

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.vtx_mem (h0 : (0 : Point2) ∈ (K : Set Point2)) (j : ℤ) :
    vtx K A j ∈ (K : Set Point2) := by sorry
