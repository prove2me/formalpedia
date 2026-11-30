-- Prove2me | Theorems.hex_37.hex_33.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionSupBound_eval_torus_dd1d42b4fba0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionSupBound_eval_torus_dd1d42b4fba0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:23.645051+00:00
-- url     : https://prove2.me/theorems/3733a2c5-3226-5ea5-9272-988d120b1f77
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Sup Bound eval torus dd1d42b4fba0: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Sup Bound eval torus dd1d42b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Sup Bound eval torus dd1d42b4fba0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Sup Bound eval torus dd1d42b4fba0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionSupBound.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionSupBound.lean#L18-L30

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_71.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionSupBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionSupBound
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionSupBound_eval_torus_dd1d42b4fba0 {f : MRingOver ℂ ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n))
    (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    eval (fun p => c p.1 * z p) f = c k₀ ^ n * eval z f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionSupBound».«eval_torus» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionSupBound_eval_torus_dd1d42b4fba0
