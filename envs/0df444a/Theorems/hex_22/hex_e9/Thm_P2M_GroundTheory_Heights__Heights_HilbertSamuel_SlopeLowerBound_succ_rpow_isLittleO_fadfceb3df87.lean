-- Prove2me | Theorems.hex_22.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SlopeLowerBound_succ_rpow_isLittleO_fadfceb3df87
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SlopeLowerBound_succ_rpow_isLittleO_fadfceb3df87
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:34.232301+00:00
-- url     : https://prove2.me/theorems/22e95a82-8c23-5652-80d3-d6f879996f6e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Slope Lower Bound succ rpow is Little O fadfceb3df87: P2 M Ground Theory Heights  Heights Hilbert Samuel Slope Lower Bound succ rpow is Little O fadf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Slope Lower Bound succ rpow is Little O fadfceb3df87 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Slope Lower Bound succ rpow is Little O fadfceb3df87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSlopeLowerBound.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSlopeLowerBound.lean#L17-L31

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_c8.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibre
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_67.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDegreePositive
import Definitions.hex_4f.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSlopeLowerBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SlopeLowerBound

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SlopeLowerBound_succ_rpow_isLittleO_fadfceb3df87 (D : ℕ) (hD : 1 ≤ D) :
    (fun n : ℕ => ((n : ℝ) + 1) ^ ((D : ℝ) - 1)) =o[atTop] fun n : ℕ => (n : ℝ) ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SlopeLowerBound».«succ_rpow_isLittleO» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SlopeLowerBound_succ_rpow_isLittleO_fadfceb3df87
