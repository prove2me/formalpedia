-- Prove2me | Theorems.hex_15.hex_4a.Thm_GlobalTheory_ThetaInValues_reg_gen
-- name    : GlobalTheory.ThetaInValues.reg_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:03:08.521014+00:00
-- url     : https://prove2.me/theorems/154a4660-3e14-5ab5-acee-05db5da41667
-- title:
--   Theta In Values: reg gen
-- statement:
--   The Theta In Values construction uses the reg gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowerSectionOfChartFunctions.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowerSectionOfChartFunctions.lean#L131-L138

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues
open ThetaCompare
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S} {y : T.left}
  {J : (T.left ⟶ A.left) → L.ι}

theorem GlobalTheory.ThetaInValues.reg_gen (hL : L.IsLB) (hJ : Good L y J) {w} {F : (T ⟶ A) → (T.left.presheaf.stalk y)ˣ} (h : Reg L y J w F)
    (m m' : T ⊗ A ⟶ A) (a b : ℤ) (e : ∀ (U : Type) [CommGroup U] h, w U h = h m ^ a * h m' ^ b) :
    ∃ u : LB.Gen (LB.LinComb L (K := Fin 2) ![m.left, m'.left] ![a, b]), u.IsGen ∧
      ∀ x, val u (ptSecT A x).left y J = F x := by sorry
