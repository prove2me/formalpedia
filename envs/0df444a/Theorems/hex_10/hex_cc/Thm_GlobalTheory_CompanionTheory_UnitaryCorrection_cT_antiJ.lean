-- Prove2me | Theorems.hex_10.hex_cc.Thm_GlobalTheory_CompanionTheory_UnitaryCorrection_cT_antiJ
-- name    : GlobalTheory.CompanionTheory.UnitaryCorrection.cT_antiJ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:14:55.781181+00:00
-- url     : https://prove2.me/theorems/10cc9b85-47b9-5e00-8518-c65d60b91160
-- title:
--   Unitary Correction: c T anti J
-- statement:
--   The Unitary Correction construction uses the c T anti J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L80-L87

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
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

theorem GlobalTheory.CompanionTheory.UnitaryCorrection.cT_antiJ (σ : L →+* L) (n : ℕ) : cT σ (antiJ L n) = antiJ L n := by sorry
