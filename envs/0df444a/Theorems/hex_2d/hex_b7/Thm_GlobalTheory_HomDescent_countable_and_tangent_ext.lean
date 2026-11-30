-- Prove2me | Theorems.hex_2d.hex_b7.Thm_GlobalTheory_HomDescent_countable_and_tangent_ext
-- name    : GlobalTheory.HomDescent.countable_and_tangent_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:38:09.781222+00:00
-- url     : https://prove2.me/theorems/2db7db3e-e5da-4ce2-afb6-a7076c8027c4
-- title:
--   Hom Descent: countable and tangent ext
-- statement:
--   The Hom Descent construction uses the countable and tangent ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PolCountableAndTangentExt.lean#L81-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PolCountableAndTangentExt.lean#L81-L98

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent

theorem GlobalTheory.HomDescent.countable_and_tangent_ext (hT : ThetaUnifAV) (hB : Out.PolBaseChangeSt) {S : Scheme.{0}}
    (t : Sp ℂ ⟶ S) (P P' : Out.PolAV S) :
    {f : (Over.pullback t).obj P.A ⟶ (Over.pullback t).obj P'.A | IsMonHom f}.Countable ∧
      ∀ f f' : (Over.pullback t).obj P.A ⟶ (Over.pullback t).obj P'.A, IsMonHom f → IsMonHom f' →
        (∀ v, IsTangent v → v ≫ f = v ≫ f') → f = f' := by sorry
