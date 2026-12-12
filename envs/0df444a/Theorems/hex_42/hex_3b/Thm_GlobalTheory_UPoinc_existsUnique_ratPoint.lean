-- Prove2me | Theorems.hex_42.hex_3b.Thm_GlobalTheory_UPoinc_existsUnique_ratPoint
-- name    : GlobalTheory.UPoinc.existsUnique_ratPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:14:34.726499+00:00
-- url     : https://prove2.me/theorems/423bc593-b9b2-5cc3-b3b6-9e8b27787168
-- title:
--   UPoinc: exists Unique rat Point
-- statement:
--   The UPoinc construction uses the exists Unique rat Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRatPointOfFiniteType.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRatPointOfFiniteType.lean#L69-L77

import Mathlib
import Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOverIff
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPolAVFiniteTypeSubring
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.UPoinc.existsUnique_ratPoint [CharZero Ω] (R : Subalgebra o Ω) {K : Type} [Field K] [CharZero K] (x : Sp K ⟶ Sp R) :
    ∃! x' : Sp K ⟶ Sp (ratHull R), x' ≫ spMap (toRat R) = x := by sorry
