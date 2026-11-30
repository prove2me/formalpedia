-- Prove2me | Theorems.hex_32.hex_3f.Thm_Ehrhart_WeightedTorusGraphWeakBridge_weightedSmoothGraphGenerator_compact_barPartial_green
-- name    : Ehrhart.WeightedTorusGraphWeakBridge.weightedSmoothGraphGenerator_compact_barPartial_green
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:52.714743+00:00
-- url     : https://prove2.me/theorems/323f85fe-bdd6-4c78-918d-c3c949216742
-- title:
--   Ehrhart.WeightedTorusGraphWeakBridge.weightedSmoothGraphGenerator_compact_barPartial_green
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
open Ehrhart.WeightedTorusGraphWeakBridge
open Set Function MeasureTheory Filter
open EqualitySaturatingKillingPaths ComplexKillingSaturationBridge DolbeaultGraphDistributionBridge
open WeightedTorusDistributionBridge
open scoped BigOperators ENNReal InnerProductSpace Topology Convolution

theorem Ehrhart.WeightedTorusGraphWeakBridge.weightedSmoothGraphGenerator_compact_barPartial_green
    {n k : ℕ} {φ : Space n → ℝ}
    (hφ : Continuous φ)
    (F : TorusCharacters.LogSpace n → ℂ)
    (hF₁ : ContDiff ℝ 1 F)
    (hperiod : ∀ q : Fin n → ℤ,
      Function.Periodic F (TorusCharacters.imaginaryShift q))
    (hF : MemLp (torusScalarRepresentative F) 2
      (WeightedTorusHilbert.weightedTorusMeasure k φ))
    (hD : MemLp (torusFunctionBarPartialRepresentative F) 2
      (WeightedTorusHilbert.weightedTorusMeasure k φ))
    {ψ : TorusCharacters.LogSpace n → ℝ}
    (hψ : ContDiff ℝ 1 ψ)
    (hψcompact : HasCompactSupport ψ)
    (j : Fin n) :
    (∫ z : TorusCharacters.LogSpace n,
      complexTorusCoverLift
        (fun p : WeightedTorusHilbert.LogTorus n =>
          torusScalarL2OfRepresentative φ F hF p) z *
        coverBarPartialTest ψ j z
      ∂(volume : Measure (TorusCharacters.LogSpace n))) =
      -(2 : ℂ) *
        (∫ z : TorusCharacters.LogSpace n,
          complexTorusCoverLift
            (fun p : WeightedTorusHilbert.LogTorus n =>
              (torusFunctionBarPartialL2 φ F hD p :
                EuclideanSpace ℂ (Fin n)) j) z * (ψ z : ℂ)
          ∂(volume : Measure (TorusCharacters.LogSpace n))) := by sorry
