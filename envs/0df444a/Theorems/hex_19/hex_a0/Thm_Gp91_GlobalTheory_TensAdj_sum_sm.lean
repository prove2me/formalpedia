-- Prove2me | Theorems.hex_19.hex_a0.Thm_Gp91_GlobalTheory_TensAdj_sum_sm
-- name    : Gp91.GlobalTheory.TensAdj.sum_sm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:06:18.738053+00:00
-- url     : https://prove2.me/theorems/19a0fa26-1856-5b2a-a30c-4cb69b48f8ed
-- title:
--   Tens Adj: sum sm
-- statement:
--   The Tens Adj construction uses the sum sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/FrepDiscreteSeriesSum.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/FrepDiscreteSeriesSum.lean#L37-L38

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_14.hex_66.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrepDiscreteSeriesSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.TensAdj
variable {k r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι]

theorem Gp91.GlobalTheory.TensAdj.sum_sm (R : Rep k r) (x : ι → R.H) (hx : ∀ c, x c ∈ R.sm) : ∑ c, x c ∈ R.sm := by sorry
