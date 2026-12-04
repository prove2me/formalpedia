-- Prove2me | Theorems.hex_47.hex_dc.Thm_OAI_PiExponent_AdmissibleBlowupMargin_uniform_margin_of_affine_curve_data
-- name    : OAI.PiExponent.AdmissibleBlowupMargin.uniform_margin_of_affine_curve_data
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:45:49.160332+00:00
-- url     : https://prove2.me/theorems/47dc7498-ca93-593d-a226-f5c582ad9851
-- title:
--   A uniform degree margin on the blowup
-- statement:
--   The numerical comparison for curves meeting the affine chart supplies one positive margin in the degree inequality for the polarizations on the blowup.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/AdmissibleBlowupMargin.lean#L30-L60

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_8f.hex_bf.Def_PiBaseB_Ampleness_AdmissibleBlowupMargin
import Definitions.hex_e9.hex_49.Def_PiBaseB_Ampleness_BlowupCurveMargin
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
open AdmissibleBlowupGeometry BlowupCurveMargin
variable (d : OAI.PiExponent.InterpolationDatum)

theorem uniform_margin_of_affine_curve_data
    (a : ℕ) (ha : 1 < a) (hample : (((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).pow a).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)).IsAmple)
    (hdata : ∀ C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      (¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange) →
      Nonempty (_root_.OAI.PiExponent.AdmissibleBlowupMargin.General.AffineCurveDegreeData d C)) :
    ∀ C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      marginCoefficient a d.sigma *
          (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).pow a).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)) C : ℝ) ≤
        (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)) C : ℝ) := by sorry

end PiExponent.AdmissibleBlowupMargin

end

end OAI
