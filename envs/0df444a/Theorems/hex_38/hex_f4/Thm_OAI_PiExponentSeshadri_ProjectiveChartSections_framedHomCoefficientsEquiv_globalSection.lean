-- Prove2me | Theorems.hex_38.hex_f4.Thm_OAI_PiExponentSeshadri_ProjectiveChartSections_framedHomCoefficientsEquiv_globalSection
-- name    : OAI.PiExponentSeshadri.ProjectiveChartSections.framedHomCoefficientsEquiv_globalSection
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:44.821579+00:00
-- url     : https://prove2.me/theorems/38f468ce-f0f6-52c3-88ae-d10b863c9726
-- title:
--   Framed coefficients of a restricted global section
-- statement:
--   The coefficient obtained from the framed morphism on an open set agrees with the coefficient obtained by restricting the global section to that open set.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/ProjectiveRepresentedCoefficient.lean#L26-L56

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

namespace PiExponentSeshadri.ProjectiveChartSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry ModuleFlasque RestrictionCohomology
open PiExponentSeshadri.FlasqueCohomology FreeOpenUnit Frames

variable {X : Scheme} (U : X.Opens) (M : X.Modules)

theorem framedHomCoefficientsEquiv_globalSection
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) (b : structureSheaf X ⟶ M) :
    framedHomCoefficientsEquiv U M e
      (freeOpenMap X.ringCatSheaf (homOfLE (show U ≤ ⊤ from le_top)) ≫
        (freeTopIso X.ringCatSheaf).hom ≫ b) =
      U.topIso.hom (coefficient e (restrictSection U.ι b)) := by sorry

end
end PiExponentSeshadri.ProjectiveChartSections

end OAI
