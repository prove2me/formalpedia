-- Prove2me | Theorems.hex_26.hex_5e.Thm_OAI_PiExponent_FormalMatrixBridge_polynomialOfCoefficients_of_weighted
-- name    : OAI.PiExponent.FormalMatrixBridge.polynomialOfCoefficients_of_weighted
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:57:05.691088+00:00
-- url     : https://prove2.me/theorems/265ed96e-10cd-5902-b624-06ac435fb873
-- title:
--   Reconstruction of a polynomial from its weighted coefficients
-- statement:
--   For a polynomial with the stated weighted support bound, collecting its coefficients on the weighted simplex and reconstructing the polynomial returns the original polynomial.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Jets/FormalJetIndices.lean#L47-L76

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

theorem polynomialOfCoefficients_of_weighted {m : ℕ}
    (W : Fin (m + 1) → ℝ) (hW : ∀ i, 0 < W i) (H : ℝ)
    (p : PiExponentApprox.FramePolynomial m)
    (hp : PiExponentApprox.HasWeightedDegreeLE W H p) :
    polynomialOfCoefficients (realWeightedSimplex W H)
      (fun a => p.coeff (InterpolationMatrix.exponentVector a.val)) = p := by sorry

end PiExponent.FormalMatrixBridge

end

end OAI
