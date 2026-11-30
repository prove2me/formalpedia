-- Prove2me | Theorems.hex_26.hex_ab.Thm_GlobalTheory_KZ_H3_KZero_gamma_mul_le
-- name    : GlobalTheory.KZ.H3.KZero.gamma_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:56.247822+00:00
-- url     : https://prove2.me/theorems/26ab1e0e-4b83-4c40-89af-2d31dafe4f79
-- title:
--   KZero: gamma mul le
-- statement:
--   The KZero construction uses the gamma mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerClassEvalEqZeroOfVanishingOnCongruence.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerClassEvalEqZeroOfVanishingOnCongruence.lean#L33-L41

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_d6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerClassEvalEqZeroOfVanishingOnCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.KZero

theorem GlobalTheory.KZ.H3.KZero.gamma_mul_le {M M' : ℕ} : CongruenceSubgroup.Gamma (M * M') ≤ CongruenceSubgroup.Gamma M := by sorry
