-- Prove2me | Theorems.hex_2f.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_eval_torus_9b754b3f44aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_eval_torus_9b754b3f44aa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:22:51.951695+00:00
-- url     : https://prove2.me/theorems/2ff092af-b090-4461-88d8-9f616d09bc5f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback eval torus 9b754b3f44aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback eval torus 9b754b3f44aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback eval torus 9b754b3f44aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback eval torus 9b754b3f44aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L83-L96

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_eval_torus_9b754b3f44aa {f : MRing ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n))
    (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    eval (fun p => c p.1 * z p) (map (Int.castRingHom ℂ) f) =
      c k₀ ^ n * eval z (map (Int.castRingHom ℂ) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«eval_torus» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_eval_torus_9b754b3f44aa
