-- Prove2me | Theorems.hex_25.hex_8e.Thm_OAI_PiExponent_AdmissibleCurveModel_existsModelData
-- name    : OAI.PiExponent.AdmissibleCurveModel.existsModelData
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:52:22.271711+00:00
-- url     : https://prove2.me/theorems/258e48ee-0f8f-57f8-ae3b-43e5bb6786cd
-- title:
--   A function-field model for a curve meeting the affine chart
-- statement:
--   An integral curve whose projected image meets the affine chart admits a normalized function-field model compatible with its coordinate functions.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/AdmissibleCurveModel.lean#L37-L82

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
import Definitions.hex_f4.hex_dd.Def_PiBaseB_Geometry_AdmissibleCurveModel
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleCurveModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry CurveNormalizationModel
variable (d : OAI.PiExponent.InterpolationDatum)

theorem existsModelData (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (hn : ¬ ∃ t : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {t})
    (hm : ∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange) :
    Nonempty (_root_.OAI.PiExponent.AdmissibleCurveModel.General.ModelData d C) := by sorry

end PiExponent.AdmissibleCurveModel

end

end OAI
