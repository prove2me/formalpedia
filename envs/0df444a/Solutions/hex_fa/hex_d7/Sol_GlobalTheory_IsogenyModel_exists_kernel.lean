-- Prove2me | solution 1 for GlobalTheory.IsogenyModel.exists_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:11:38.878325+00:00
-- url     : https://prove2.me/submissions/37e2a793-4466-426b-b04a-bf744788cdca

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_85.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfIsSchemeTheoreticallyDominantOfFractionRing
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIdPowEqOneOfIsFiniteOfFlat
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_ef.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodModelOfIsogeny
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_Retract_isClosedImmersion_section
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_exists_grpObj_of_mono
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory
open GlobalTheory.IsogenyModel
variable {S : Scheme.{0}}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
variable {S : Scheme.{0}}
namespace GlobalTheory.IsogenyModel
namespace _root_.GlobalTheory.IsogenyModel
theorem _root_.solution {G B : Over S} [GrpObj G] [GrpObj B] [IsSeparated B.hom] (f : G ⟶ B)
    [IsMonHom f] [IsFinite f.left] :
    ∃ (Z : Over S) (_ : GrpObj Z) (i : Z ⟶ G), IsMonHom i ∧ IsClosedImmersion i.left ∧
      IsFinite Z.hom ∧ IsPullback i (toUnit Z) f η[B] := by
  have hP := IsPullback.of_hasPullback f η[B]
  have hL := IsPullback.map (Over.forget S) hP
  haveI : IsClosedImmersion η[B].left :=
    _root_.GlobalTheory.Retract.isClosedImmersion_section (f := 𝟙 S) (r := B.hom) (Over.w η[B])
      (Category.comp_id _)
  haveI : Mono η[B] := ⟨fun a b _ => toUnit_unique a b⟩
  set i := pullback.fst f η[B] with hi
  have key : ∀ {X : Over S} (a : X ⟶ pullback f η[B]), (a ≫ i) ≫ f = 1 := fun a => by
    rw [Category.assoc, hi, pullback.condition, ← Category.assoc,
      toUnit_unique (a ≫ pullback.snd f η[B]) (toUnit _), ← Hom.one_def]
  have key1 : i ≫ f = 1 := by simpa using key (𝟙 _)
  have hinv : ∀ {X : Over S} (a : X ⟶ G), a⁻¹ ≫ f = (a ≫ f)⁻¹ := by
    intro X a
    exact GrpObj.inv_comp a f
  obtain ⟨inst, hmon⟩ := _root_.GlobalTheory.exists_grpObj_of_mono i
    (pullback.lift η[G] (𝟙 _) (by simp))
    (pullback.lift ((fst _ _ ≫ i) * (snd _ _ ≫ i)) (toUnit _)
      (by rw [mul_comp, key, key, _root_.mul_one, Hom.one_def]))
    (pullback.lift i⁻¹ (toUnit _) (by rw [hinv, key1, _root_.inv_one, Hom.one_def]))
    (pullback.lift_fst _ _ _)
    (by rw [pullback.lift_fst, Hom.mul_def, lift_fst_comp_snd_comp])
    (by rw [pullback.lift_fst, Hom.inv_def])
  refine ⟨pullback f η[B], inst, i, hmon, ?_, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) hL.flip (show IsClosedImmersion η[B].left from inferInstance)
  · have hw := Over.w (pullback.snd f η[B])
    have : IsFinite (pullback.snd f η[B]).left :=
      MorphismProperty.of_isPullback (P := @IsFinite) hL (show IsFinite f.left from inferInstance)
    rw [← hw]
    simpa using this
  · simpa [toUnit_unique (pullback.snd f η[B]) (toUnit _)] using hP
end _root_.GlobalTheory.IsogenyModel
end GlobalTheory.IsogenyModel
