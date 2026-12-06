-- Prove2me | Theorems.hex_09.hex_e1.Thm_GlobalTheory_KeyFam_connFam_holds
-- name    : GlobalTheory.KeyFam.connFam_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:33:43.172486+00:00
-- url     : https://prove2.me/theorems/09e14bcc-ce09-5da1-9969-2bf4f8a20e44
-- title:
--   Key Fam: conn Fam holds
-- statement:
--   The Key Fam construction uses the conn Fam holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ConnFamHolds.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ConnFamHolds.lean#L14-L17

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_33.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDatumConnectedFamilyOfPolarizedArithmeticFamiStatement
import Definitions.hex_80.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PolarizedFamilyOfThetaUniformizationStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaUniformisationComplexAbelianVarieties
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TorusAlgebraicHolds
import Definitions.hex_37.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ConnFamHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.KeyFam

theorem GlobalTheory.KeyFam.connFam_holds : GlobalTheory.KeyKa.ConnFam := by sorry
