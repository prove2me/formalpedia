-- Prove2me | Theorems.hex_32.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_exists_common_7017ca4ebf56
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_exists_common_7017ca4ebf56
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:09.277269+00:00
-- url     : https://prove2.me/theorems/32303cd8-b2eb-553b-93d4-2bcf2b5dead1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread exists common 7017ca4ebf56: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread exists common 7017ca4ebf56
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread exists common 7017ca4ebf56 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread exists common 7017ca4ebf56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpread.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpread.lean#L13-L21

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_f5.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpread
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftSpread

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_exists_common_7017ca4ebf56 {α : Type} [Fintype α] (Q : α → ℕ → Prop) (hQ : ∀ a n k, Q a n → Q a (k * n))
    (h : ∀ a, ∃ n, 1 ≤ n ∧ Q a n) : ∃ n, 1 ≤ n ∧ ∀ a, Q a n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftSpread».«exists_common» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_exists_common_7017ca4ebf56
