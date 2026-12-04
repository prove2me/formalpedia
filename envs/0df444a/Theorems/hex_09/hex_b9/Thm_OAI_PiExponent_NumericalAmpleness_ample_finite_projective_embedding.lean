-- Prove2me | Theorems.hex_09.hex_b9.Thm_OAI_PiExponent_NumericalAmpleness_ample_finite_projective_embedding
-- name    : OAI.PiExponent.NumericalAmpleness.ample_finite_projective_embedding
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:57:50.959833+00:00
-- url     : https://prove2.me/theorems/09b9e4e3-3e3e-59db-aeaf-7d66997d6093
-- title:
--   A finite projective embedding from an ample line bundle
-- statement:
--   Under the stated properness and ampleness hypotheses over the complex numbers there is a closed immersion into a finite-dimensional projective space over the base.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/AmpleFiniteProjectiveEmbedding.lean#L14-L44

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.ProjectiveO1
variable {X : Scheme.{0}}

theorem ample_finite_projective_embedding [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) :
    ∃ r : ℕ, ∃ i : X ⟶ projectiveSpace ℂ (Fin (r+1)),
      IsClosedImmersion i ∧ i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p := by sorry

end
end PiExponent.NumericalAmpleness

end OAI
