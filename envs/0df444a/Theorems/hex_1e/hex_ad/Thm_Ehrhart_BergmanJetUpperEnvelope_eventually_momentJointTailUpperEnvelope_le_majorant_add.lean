-- Prove2me | Theorems.hex_1e.hex_ad.Thm_Ehrhart_BergmanJetUpperEnvelope_eventually_momentJointTailUpperEnvelope_le_majorant_add
-- name    : Ehrhart.BergmanJetUpperEnvelope.eventually_momentJointTailUpperEnvelope_le_majorant_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:48.222718+00:00
-- url     : https://prove2.me/theorems/1ead1287-8edf-42bc-975a-eed50c1b35f5
-- title:
--   Ehrhart.BergmanJetUpperEnvelope.eventually_momentJointTailUpperEnvelope_le_majorant_add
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
open Ehrhart.BergmanJetUpperEnvelope
open Set Function Filter MeasureTheory Module
open MomentOptimizer MomentFirstVariation MomentTargetGeodesic MomentRegularity MomentWeakBergman
open BergmanJetGeodesic BergmanJetRealGeodesic ActualJetUpperEnvelope
open scoped BigOperators ENNReal InnerProductSpace Topology

theorem Ehrhart.BergmanJetUpperEnvelope.eventually_momentJointTailUpperEnvelope_le_majorant_add
    {n : ℕ} (K : CenteredBody n)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (p : TorusCharacters.LogSpace n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ q : PositiveJointLogSpace n,
      momentJointTailUpperEnvelope K F htransport p r q ≤
        momentJointMajorant K F q + ε := by sorry
