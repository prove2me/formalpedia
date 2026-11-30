-- Prove2me | Theorems.hex_18.hex_f8.Thm_GlobalTheory_Ex_UnitVal_isDominant_sub
-- name    : GlobalTheory.Ex.UnitVal.isDominant_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:08:46.518174+00:00
-- url     : https://prove2.me/theorems/18f87a68-84de-58f4-bf05-47036c062ebe
-- title:
--   Unit Val: is Dominant sub
-- statement:
--   The Unit Val construction uses the is Dominant sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IntegralGaugeValuesAreValuationUnits.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IntegralGaugeValuesAreValuationUnits.lean#L72-L74

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_de.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralGaugeValuesAreValuationUnits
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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [Field C] [Algebra (FractionRing R) C]
  {N : NumD C} {ν : NumOf D C N} {S : ValuationSubring C} {s : Sp S ⟶ Sp R}

theorem GlobalTheory.Ex.UnitVal.isDominant_sub : IsDominant (spMap S.subtype) := by sorry
