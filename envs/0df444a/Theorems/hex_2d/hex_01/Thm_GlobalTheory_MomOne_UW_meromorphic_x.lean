-- Prove2me | Theorems.hex_2d.hex_01.Thm_GlobalTheory_MomOne_UW_meromorphic_x
-- name    : GlobalTheory.MomOne.UW.meromorphic_x
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:18.18536+00:00
-- url     : https://prove2.me/theorems/2d017b70-96d7-4f2d-a0fc-4c2a46fc7c13
-- title:
--   UW: meromorphic x
-- statement:
--   The UW construction uses the meromorphic x property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L95-L97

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

theorem GlobalTheory.MomOne.UW.meromorphic_x : Meromorphic M.x := by sorry
