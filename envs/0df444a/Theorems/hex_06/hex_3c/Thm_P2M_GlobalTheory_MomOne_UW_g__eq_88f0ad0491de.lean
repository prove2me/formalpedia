-- Prove2me | Theorems.hex_06.hex_3c.Thm_P2M_GlobalTheory_MomOne_UW_g__eq_88f0ad0491de
-- name    : P2M_GlobalTheory_MomOne_UW_g__eq_88f0ad0491de
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:29:06.323831+00:00
-- url     : https://prove2.me/theorems/063cfb45-b4a2-4cef-8a09-6ab721845dd1
-- title:
--   P2 M Global Theory Mom One UW g  eq 88f0ad0491de: P2 M Global Theory Mom One UW g  eq 88f0ad0491de
-- statement:
--   The P2 M Global Theory Mom One UW g  eq 88f0ad0491de construction uses the P2 M Global Theory Mom One UW g  eq 88f0ad0491de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L22-L32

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

theorem P2M_GlobalTheory_MomOne_UW_g__eq_88f0ad0491de (h : M.Ok) : M.L.g₃ = M.c ^ 6 * ((-(M.ι.symm M.W.a₁ ^ 2 + 4 * M.ι.symm M.W.a₂) ^ 3 +
    36 * (M.ι.symm M.W.a₁ ^ 2 + 4 * M.ι.symm M.W.a₂) *
      (2 * M.ι.symm M.W.a₄ + M.ι.symm M.W.a₁ * M.ι.symm M.W.a₃) -
    216 * (M.ι.symm M.W.a₃ ^ 2 + 4 * M.ι.symm M.W.a₆)) / 216) := by sorry

alias «GlobalTheory».«MomOne».«UW».«g₃_eq» := P2M_GlobalTheory_MomOne_UW_g__eq_88f0ad0491de
