-- Prove2me | Theorems.hex_06.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_matCLM_apply_e2566b0d42eb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_matCLM_apply_e2566b0d42eb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:19:26.113431+00:00
-- url     : https://prove2.me/theorems/06867670-5e36-511e-a0ac-4cc685935382
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics mat CLM apply e2566b0d42eb: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics mat CLM apply e2566b0d42eb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics mat CLM apply e2566b0d42eb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics mat CLM apply e2566b0d42eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean#L58-L61

import Mathlib
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_dd.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageMetrics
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageMetrics

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_matCLM_apply_e2566b0d42eb {κ J : Type} [Fintype κ] [Fintype J] (N : Matrix κ J ℤ) (u : J → ℂ) :
    matCLM N u = fun i => ∑ j, (N i j : ℂ) * u j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageMetrics».«matCLM_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_matCLM_apply_e2566b0d42eb
