-- Prove2me | Theorems.hex_17.hex_35.Thm_GlobalTheory_DivPtsUnram_spMap_eq_of_subring
-- name    : GlobalTheory.DivPtsUnram.spMap_eq_of_subring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:12:01.501995+00:00
-- url     : https://prove2.me/theorems/17355f1e-f4e0-5cda-97ec-845cbc73ad57
-- title:
--   Div Pts Unram: sp Map eq of subring
-- statement:
--   The Div Pts Unram construction uses the sp Map eq of subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientPointsFirstCoordinateUnramifiedSubring.lean#L147-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientPointsFirstCoordinateUnramifiedSubring.lean#L147-L159

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramSub
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_d4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPointsFirstCoordinateUnramifiedSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.DivPtsUnram

theorem GlobalTheory.DivPtsUnram.spMap_eq_of_subring {V F : Type} [CommRing V] [Field F] (iV : V →+* F) (T₁ : Subring F) (f₁ : V →+* T₁)
    (hf₁ : ∀ v, (f₁ v : F) = iV v) (a : Sp T₁ ⟶ Sp V) (ha : spMap T₁.subtype ≫ a = spMap iV) : a = spMap f₁ := by sorry
