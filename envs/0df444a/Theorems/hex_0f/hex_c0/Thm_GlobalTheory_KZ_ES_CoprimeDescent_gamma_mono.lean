-- Prove2me | Theorems.hex_0f.hex_c0.Thm_GlobalTheory_KZ_ES_CoprimeDescent_gamma_mono
-- name    : GlobalTheory.KZ.ES.CoprimeDescent.gamma_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:42:25.259243+00:00
-- url     : https://prove2.me/theorems/0fc03273-01eb-57c3-8187-42a13d32e1c2
-- title:
--   Coprime Descent: gamma mono
-- statement:
--   The Coprime Descent construction uses the gamma mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassInvariantDescentCoprimeLevelModPow.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassInvariantDescentCoprimeLevelModPow.lean#L162-L165

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_69.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfCocycleRightActionCharZero
import Definitions.hex_7f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZModStatement
import Definitions.hex_4a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTranslatesLevelAndScalarModStatement
import Definitions.hex_f9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassInvariantDescentCoprimeLevelModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.CoprimeDescent

theorem GlobalTheory.KZ.ES.CoprimeDescent.gamma_mono {M N : ℕ} (h : M ∣ N) : CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma M := by sorry
