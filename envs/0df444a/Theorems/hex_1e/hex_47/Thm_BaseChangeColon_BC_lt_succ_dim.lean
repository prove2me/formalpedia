-- Prove2me | Theorems.hex_1e.hex_47.Thm_BaseChangeColon_BC_lt_succ_dim
-- name    : BaseChangeColon.BC.lt_succ_dim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:27:01.524957+00:00
-- url     : https://prove2.me/theorems/1e47cd0c-54fb-5bd6-9978-773e73fe650b
-- title:
--   BC: lt succ dim
-- statement:
--   The BC construction uses the lt succ dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/OfIdealCycleNe.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/OfIdealCycleNe.lean#L41-L43

import Mathlib
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_5f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PLocCyclePos
import Definitions.hex_b1.hex_f0.Def_Development_WeilBound_CoreStatements_IdealCycleValues_OfIdealCycleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem BaseChangeColon.BC.lt_succ_dim {a : WithBot ℕ∞} {d c : ℕ} (h : a < ((d + c : ℕ) : WithBot ℕ∞)) :
    a < ((d + 1 + c : ℕ) : WithBot ℕ∞) := by sorry
