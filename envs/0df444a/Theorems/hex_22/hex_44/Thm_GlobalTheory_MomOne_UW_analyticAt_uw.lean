-- Prove2me | Theorems.hex_22.hex_44.Thm_GlobalTheory_MomOne_UW_analyticAt_uw
-- name    : GlobalTheory.MomOne.UW.analyticAt_uw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:00:52.113808+00:00
-- url     : https://prove2.me/theorems/2244dd2e-b633-5753-b9d1-a03fef0534d9
-- title:
--   UW: analytic At uw
-- statement:
--   The UW construction uses the analytic At uw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L153-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L153-L159

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)

theorem GlobalTheory.MomOne.UW.analyticAt_uw {z : ℂ} (hz : z ∉ M.L.lattice) (hy : M.y z ≠ 0) :
    AnalyticAt ℂ M.u z ∧ AnalyticAt ℂ M.w z := by sorry
