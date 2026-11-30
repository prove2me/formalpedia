-- Prove2me | Theorems.hex_37.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_maDensity_congr_6fc2ebc19f8e
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_maDensity_congr_6fc2ebc19f8e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:01.485135+00:00
-- url     : https://prove2.me/theorems/37a2d9fd-5043-4e9a-85c0-fe5472378b31
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt ma Density congr 6fc2ebc19f8e: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt ma Density congr 6fc2ebc19f8e
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt ma Density congr 6fc2ebc19f8e construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt ma Density congr 6fc2ebc19f8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L106-L109

import Mathlib
import Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
import Definitions.hex_cb.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyInvariant
import Definitions.hex_94.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyCocycle
import Definitions.hex_c9.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartEnergyDiagonalAlt

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_maDensity_congr_6fc2ebc19f8e {D : ℕ} (φ ψ : Fin D → (Fin D → ℂ) → ℝ) (h : ∀ j, cxHessian (φ j) = cxHessian (ψ j))
    (z : Fin D → ℂ) : maDensity φ z = maDensity ψ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«maDensity_congr» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_maDensity_congr_6fc2ebc19f8e
