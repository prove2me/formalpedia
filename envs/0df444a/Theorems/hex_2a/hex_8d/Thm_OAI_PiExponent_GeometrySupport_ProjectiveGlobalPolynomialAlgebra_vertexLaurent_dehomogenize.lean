-- Prove2me | Theorems.hex_2a.hex_8d.Thm_OAI_PiExponent_GeometrySupport_ProjectiveGlobalPolynomialAlgebra_vertexLaurent_dehomogenize
-- name    : OAI.PiExponent.GeometrySupport.ProjectiveGlobalPolynomialAlgebra.vertexLaurent_dehomogenize
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:56:00.986563+00:00
-- url     : https://prove2.me/theorems/2a8d57b9-1aa8-54fb-81bb-adbcf1699acc
-- title:
--   The Laurent expression of a dehomogenized section
-- statement:
--   Dehomogenizing a homogeneous polynomial on a standard projective chart and passing to its Laurent expression recovers the Laurent expression of the homogeneous polynomial.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/ProjectiveGlobalPolynomialAlgebra.lean#L82-L98

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveGlobalPolynomialAlgebra
noncomputable section
open scoped BigOperators
open MvPolynomial
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponentSeshadri.Projective

variable {σ K : Type*} [Fintype σ] [CommRing K]

theorem vertexLaurent_dehomogenize (i : σ) (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule σ K n) :
    vertexLaurent i (n : ℤ) (dehomogenize i p.val) = GradedH0.polynomialLaurent n p := by sorry

end
end PiExponent.GeometrySupport.ProjectiveGlobalPolynomialAlgebra

end OAI
