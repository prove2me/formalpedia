-- Prove2me | Theorems.hex_07.hex_95.Thm_GlobalTheory_MomOne_UW_norm_x_lt
-- name    : GlobalTheory.MomOne.UW.norm_x_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:00.918224+00:00
-- url     : https://prove2.me/theorems/0795887f-5489-4457-a9ef-848b38b9fee7
-- title:
--   UW: norm x lt
-- statement:
--   The UW construction uses the norm x lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L265-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L265-L304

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

theorem GlobalTheory.MomOne.UW.norm_x_lt (h : M.Ok) {z : ℂ} (hz : z ∉ M.L.lattice) (hx : 1 < ‖M.ι (M.x z)‖) :
    ‖M.ι (M.x z)‖ < ‖M.ι (M.y z)‖ := by sorry
