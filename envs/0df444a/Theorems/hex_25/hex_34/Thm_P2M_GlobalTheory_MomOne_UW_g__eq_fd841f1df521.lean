-- Prove2me | Theorems.hex_25.hex_34.Thm_P2M_GlobalTheory_MomOne_UW_g__eq_fd841f1df521
-- name    : P2M_GlobalTheory_MomOne_UW_g__eq_fd841f1df521
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:51:01.68866+00:00
-- url     : https://prove2.me/theorems/25348f8c-9d75-4ea4-8ccc-e611de099652
-- title:
--   P2 M Global Theory Mom One UW g  eq fd841f1df521: P2 M Global Theory Mom One UW g  eq fd841f1df521
-- statement:
--   The P2 M Global Theory Mom One UW g  eq fd841f1df521 construction uses the P2 M Global Theory Mom One UW g  eq fd841f1df521 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L12-L20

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

theorem P2M_GlobalTheory_MomOne_UW_g__eq_fd841f1df521 (h : M.Ok) : M.L.g₂ = M.c ^ 4 * (((M.ι.symm M.W.a₁ ^ 2 + 4 * M.ι.symm M.W.a₂) ^ 2 -
    24 * (2 * M.ι.symm M.W.a₄ + M.ι.symm M.W.a₁ * M.ι.symm M.W.a₃)) / 12) := by sorry

alias «GlobalTheory».«MomOne».«UW».«g₂_eq» := P2M_GlobalTheory_MomOne_UW_g__eq_fd841f1df521
