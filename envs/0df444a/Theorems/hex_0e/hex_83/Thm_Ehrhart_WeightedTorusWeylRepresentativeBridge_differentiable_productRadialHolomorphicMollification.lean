-- Prove2me | Theorems.hex_0e.hex_83.Thm_Ehrhart_WeightedTorusWeylRepresentativeBridge_differentiable_productRadialHolomorphicMollification
-- name    : Ehrhart.WeightedTorusWeylRepresentativeBridge.differentiable_productRadialHolomorphicMollification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:53.846488+00:00
-- url     : https://prove2.me/theorems/0e83e7d8-956b-4bdc-801e-a3737d6a3a7e
-- title:
--   Ehrhart.WeightedTorusWeylRepresentativeBridge.differentiable_productRadialHolomorphicMollification
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.WeightedTorusWeylRepresentativeBridge
open Set MeasureTheory Filter Complex
open scoped BigOperators ContDiff Convolution ENNReal Topology
open DolbeaultRegularity DolbeaultGraphDistributionBridge

theorem Ehrhart.WeightedTorusWeylRepresentativeBridge.differentiable_productRadialHolomorphicMollification
    {n : ℕ}
    {g : TorusCharacters.LogSpace n → ℂ}
    (hg : LocallyIntegrable g
      (volume : Measure (TorusCharacters.LogSpace n)))
    (hweak : (∀ weakTest, ContDiff ℝ 1 weakTest → HasCompactSupport weakTest →
      ∀ weakCoordinate,
        (∫ weakPoint, g weakPoint *
          coverBarPartialTest weakTest weakCoordinate weakPoint) = 0)) :
    Differentiable ℂ (productRadialHolomorphicMollification g) := by sorry
