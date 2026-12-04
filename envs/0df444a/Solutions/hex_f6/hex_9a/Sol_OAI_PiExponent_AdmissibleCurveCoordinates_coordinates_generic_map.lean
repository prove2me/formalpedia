-- Prove2me | solution 1 for OAI.PiExponent.AdmissibleCurveCoordinates.coordinates_generic_map
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:52:27.415485+00:00
-- url     : https://prove2.me/submissions/040393be-585e-4d22-916b-11188148dad3

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_ed.hex_33.Def_PiBaseB_Geometry_AdmissibleCurveCoordinates
import Definitions.hex_71.hex_5d.Def_PiBaseB_Geometry_AdmissibleCurveImage
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
import Theorems.hex_84.hex_88.Thm_OAI_PiExponent_CurveImageAffineCoordinates_coordinates_generic_map
namespace OAI

noncomputable section
namespace PiExponent.CurveImageAffineCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C X : Scheme.{0}} {ι : Type}

theorem affinePresentation_over (p : X ⟶ Spec (.of ℂ))
    (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))) :
    affinePresentation i j ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)) =
      (affinePart i j).2.fromSpec ≫ i ≫ p := by
  rw [← hj, ← Category.assoc, affinePresentation_comp, Category.assoc]

end PiExponent.CurveImageAffineCoordinates

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleCurveCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry
open CurveImageAffineCoordinates
variable (d : OAI.PiExponent.InterpolationDatum)
variable (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
variable (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x})

variable (hm : ∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange)

theorem _root_.PiBaseBProof.OAI_PiExponent_AdmissibleCurveCoordinates_coordinates_generic_map :
    letI := _root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.sourceAlgebra d C
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.coordinates d C hn hm)).toRingHom) ≫
      _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d = C.scheme.fromSpecStalk (genericPoint C.scheme) ≫
        C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d := by
  let := _root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.sourceAlgebra d C
  let := _root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageAlgebra d C hn
  let := _root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.chart_nonempty d C hn hm
  have himage := CurveImageAffineCoordinates.coordinates_generic_map
    (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageStructure d C hn) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.chart d C hn) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.chartPresentation d C hn)
    (affinePresentation_over (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d) _ _ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart_over d))
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageCurve d C hn).embedding (affinePresentation_comp _ _)
  have he : (MvPolynomial.aeval (R := ℂ) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.coordinates d C hn hm)).toRingHom =
      (_root_.OAI.PiExponent.AdmissibleCurveImage.General.functionFieldIso d C hn).hom.hom.comp
        (MvPolynomial.aeval (R := ℂ) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageCoordinates d C hn hm)).toRingHom := by
    apply congrArg AlgHom.toRingHom
      (show MvPolynomial.aeval (R := ℂ) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.coordinates d C hn hm) =
        (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.fieldEquiv d C hn).toAlgHom.comp
          (MvPolynomial.aeval (R := ℂ) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageCoordinates d C hn hm)) from ?_)
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rfl
  rw [he, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc]
  rw [show Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := ℂ) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageCoordinates d C hn hm)).toRingHom) ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d =
      (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageCurve d C hn).scheme.fromSpecStalk (genericPoint (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageCurve d C hn).scheme) ≫
        (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.imageCurve d C hn).embedding from himage]
  exact _root_.OAI.PiExponent.AdmissibleCurveImage.General.functionFieldIso_generic d C hn

end PiExponent.AdmissibleCurveCoordinates

end

end OAI

theorem solution : type_of% @PiBaseBProof.OAI_PiExponent_AdmissibleCurveCoordinates_coordinates_generic_map := @PiBaseBProof.OAI_PiExponent_AdmissibleCurveCoordinates_coordinates_generic_map
