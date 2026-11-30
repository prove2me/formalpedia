-- Prove2me | Theorems.hex_0c.hex_b7.Thm_Ehrhart_WeightedTorusWeylRadialIntegrationBridge_productRadialWeighted_integral_eq_coordinateFubini
-- name    : Ehrhart.WeightedTorusWeylRadialIntegrationBridge.productRadialWeighted_integral_eq_coordinateFubini
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:53.846488+00:00
-- url     : https://prove2.me/theorems/0cb74e48-be74-4ec9-b7ad-35b5fd770ab4
-- title:
--   Ehrhart.WeightedTorusWeylRadialIntegrationBridge.productRadialWeighted_integral_eq_coordinateFubini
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
open Ehrhart.WeightedTorusWeylRadialIntegrationBridge
open Set MeasureTheory Filter Complex
open scoped BigOperators ContDiff Convolution ENNReal Topology
open WeightedTorusWeylRepresentativeBridge

theorem Ehrhart.WeightedTorusWeylRadialIntegrationBridge.productRadialWeighted_integral_eq_coordinateFubini
    {n : ℕ}
    {F : TorusCharacters.LogSpace (n + 1) → ℂ}
    (hF : Continuous F)
    (i : Fin (n + 1)) :
    (∫ w : TorusCharacters.LogSpace (n + 1),
      productRadialWeightedIntegrand F w) =
      ∫ y : TorusCharacters.LogSpace n,
        ∫ x : ℂ,
          productRadialWeightedIntegrand F
            (i.insertNth x y) := by sorry
