-- Prove2me | Theorems.hex_18.hex_8b.Thm_GlobalTheory_KeyFamUnit_famUnit
-- name    : GlobalTheory.KeyFamUnit.famUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:20:19.824332+00:00
-- url     : https://prove2.me/theorems/188bb636-5ebc-5baf-8c5d-7441283098f1
-- title:
--   Key Fam Unit: fam Unit
-- statement:
--   The Key Fam Unit construction uses the fam Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/FamUnit.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/FamUnit.lean#L13-L17

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsUnitThetaKeyRuleSmoothBase
import Definitions.hex_26.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsValueOfGeneric
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
open GlobalTheory GlobalTheory.KeyFamUnit

theorem GlobalTheory.KeyFamUnit.famUnit : ∀ κ : Rule, Funct κ → UnitSp κ → FamUnit κ := by sorry
