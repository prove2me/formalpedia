-- Prove2me | Theorems.hex_40.hex_63.Thm_P2M_GlobalTheory_HalfTranslate_valAt__self_d2f5d248cd12
-- name    : P2M_GlobalTheory_HalfTranslate_valAt__self_d2f5d248cd12
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:52.669776+00:00
-- url     : https://prove2.me/theorems/4063db1b-306a-4739-a134-ddbdf91155ee
-- title:
--   P2 M Global Theory Half Translate val At  self d2f5d248cd12: P2 M Global Theory Half Translate val At  self d2f5d248cd12
-- statement:
--   The P2 M Global Theory Half Translate val At  self d2f5d248cd12 construction uses the P2 M Global Theory Half Translate val At  self d2f5d248cd12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaNormalFormTranslateHalfPeriod.lean#L187-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaNormalFormTranslateHalfPeriod.lean#L187-L190

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
variable {X Y : Scheme.{0}}
variable {L : LB X} {L' : LB Y} {F : Y ⟶ X}

theorem P2M_GlobalTheory_HalfTranslate_valAt__self_d2f5d248cd12 (hL : L.IsLB) (x : Sp ℂ ⟶ X) {j : L.ι} (hj : ⊤ ≤ x ⁻¹ᵁ L.U j) :
    valAt' x (L.U j ⊓ L.U j) (L.g j j).val = 1 := by sorry

alias «GlobalTheory».«HalfTranslate».«valAt'_self» := P2M_GlobalTheory_HalfTranslate_valAt__self_d2f5d248cd12
