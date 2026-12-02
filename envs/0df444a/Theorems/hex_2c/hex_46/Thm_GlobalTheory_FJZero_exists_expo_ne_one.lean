-- Prove2me | Theorems.hex_2c.hex_46.Thm_GlobalTheory_FJZero_exists_expo_ne_one
-- name    : GlobalTheory.FJZero.exists_expo_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:55:04.100922+00:00
-- url     : https://prove2.me/theorems/2c46e821-c849-529d-807f-a2eb5983def3
-- title:
--   FJZero: exists expo ne one
-- statement:
--   The FJZero construction uses the exists expo ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FirstMinimumEqZeroOfRankZero.lean#L49-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FirstMinimumEqZeroOfRankZero.lean#L49-L97

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.FD
open scoped Pointwise
open GlobalTheory GlobalTheory.FJZero
variable {Ψ : Type} [Fintype Ψ]

theorem GlobalTheory.FJZero.exists_expo_ne_one {ι : Type*} [Countable ι] (ν : ι → Ψ → ℝ) :
    ∃ v : Ψ → ℝ, ∀ i, ν i ≠ 0 → expo (ν i) v ≠ 1 := by sorry
