-- Prove2me | Theorems.hex_1b.hex_70.Thm_GlobalTheory_CompanionTheory_UnitaryCorrection_antiJ_apply
-- name    : GlobalTheory.CompanionTheory.UnitaryCorrection.antiJ_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:00:04.850741+00:00
-- url     : https://prove2.me/theorems/1b70cc3d-b796-51bf-9b91-fe94eb2a095b
-- title:
--   Unitary Correction: anti J apply
-- statement:
--   The Unitary Correction construction uses the anti J apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L60-L67

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
import Theorems.hex_09.hex_5d.Thm_GlobalTheory_DualDivU_antiJ_apply
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitaryCorrection
variable {L : Type} [Field L]

theorem GlobalTheory.CompanionTheory.UnitaryCorrection.antiJ_apply {n : ℕ} (i j : Fin n) :
    antiJ L n i j = if j = Fin.rev i then 1 else 0 := by sorry
