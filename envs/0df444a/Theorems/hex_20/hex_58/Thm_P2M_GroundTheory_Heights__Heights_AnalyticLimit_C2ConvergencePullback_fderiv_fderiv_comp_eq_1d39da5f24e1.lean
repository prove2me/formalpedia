-- Prove2me | Theorems.hex_20.hex_58.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_fderiv_fderiv_comp_eq_1d39da5f24e1
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_fderiv_fderiv_comp_eq_1d39da5f24e1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:51.541848+00:00
-- url     : https://prove2.me/theorems/20581bc3-d9df-5f1a-8315-924b98c04efb
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback fderiv fderiv comp eq 1d39da5f24e1: P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback fderiv fderiv
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback fderiv fderiv comp eq 1d39da5f24e1 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback fderiv fderiv comp eq 1d39da5f24e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TendstoLocallyUniformlyOnOfNhds.lean#L54-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TendstoLocallyUniformlyOnOfNhds.lean#L54-L82

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_fderiv_fderiv_comp_eq_1d39da5f24e1 {W : Set X} (hW : IsOpen W) {τ : X → Y}
    (hτ : ∀ y ∈ W, ContDiffAt ℝ 2 τ y) {U : Set Y} (hWU : MapsTo τ W U) {H : Y → ℝ}
    (hH : ∀ z ∈ U, ContDiffAt ℝ 2 H z) {Fh : X → ℝ} (hF : ∀ y ∈ W, Fh y = H (τ y)) {y : X}
    (hy : y ∈ W) :
    fderiv ℝ Fh y = (fderiv ℝ H (τ y)).comp (fderiv ℝ τ y) ∧
    fderiv ℝ (fderiv ℝ Fh) y =
      (compL ℝ X Y ℝ (fderiv ℝ H (τ y))).comp (fderiv ℝ (fderiv ℝ τ) y) +
        ((compL ℝ X Y ℝ).flip (fderiv ℝ τ y)).comp
          ((fderiv ℝ (fderiv ℝ H) (τ y)).comp (fderiv ℝ τ y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«C2ConvergencePullback».«fderiv_fderiv_comp_eq» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_fderiv_fderiv_comp_eq_1d39da5f24e1
