-- Prove2me | Theorems.hex_21.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_along_5097d6253b5e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_along_5097d6253b5e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:04.012832+00:00
-- url     : https://prove2.me/theorems/217c4605-0f58-54ef-9ac7-b668f539b7f3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb along 5097d6253b5e: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb along 5097d6253b5e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb along 5097d6253b5e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb along 5097d6253b5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L144-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L144-L167

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_a0.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviHolPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_along_5097d6253b5e {ξ : (J → ℂ) → ℝ} {a φ : (J → ℂ) → ℂ} {z : J → ℂ} (hξ : ContDiffAt ℝ 2 ξ z)
    (ha : AnalyticAt ℂ a z) (hφ : AnalyticAt ℂ φ z) (hφ0 : φ z = 0)
    (hu : ContDiffAt ℝ 2 (fun x => ξ x * (‖a x + φ x‖ ^ 2 - ‖a x‖ ^ 2)) z) (v : J → ℂ)
    (hv : fderiv ℂ φ z v = 0) :
    fderiv ℝ (fun x => ξ x * (‖a x + φ x‖ ^ 2 - ‖a x‖ ^ 2)) z v = 0 ∧
      fderiv ℝ (fderiv ℝ fun x => ξ x * (‖a x + φ x‖ ^ 2 - ‖a x‖ ^ 2)) z v v =
        2 * ξ z * inner ℝ (a z) (fderiv ℝ (fderiv ℝ φ) z v v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviHolPerturb».«along» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_along_5097d6253b5e
