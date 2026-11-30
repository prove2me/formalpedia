-- Prove2me | solution 1 for GlobalTheory.CMCurveTest.isLieNormSq_scaleVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:17:26.63881+00:00
-- url     : https://prove2.me/submissions/642a75b3-3fc2-4d7d-868d-ae9974bd676b

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Theorems.hex_65.hex_1b.Thm_GlobalTheory_CMCurveTest_isVecOver_scaleVec
import Theorems.hex_8b.hex_84.Thm_GlobalTheory_CMCurveTest_isDiff_scaleVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.CMCurveTest
variable {R : Type} [CommRing R]
namespace GlobalTheory.CMCurveTest
theorem _root_.solution {P : Out.PolAV (Sp R)} {v : epsR R ⟶ P.A} {s : R →+* ℂ} {r : ℝ}
    (h : IsLieNormSq P v s r) (c : R) : IsLieNormSq P (scaleVec c v) s (‖s c‖ ^ 2 * r) := by
  obtain ⟨P', φ, v', u, Hm, χ, w, h1, h2, h3, h4, rfl⟩ := h
  refine ⟨P', φ, scaleVec (s c) v', u, Hm, χ, s c • w, h1, isVecOver_scaleVec h2 c, h3, isDiff_scaleVec u h4 _, ?_⟩
  have : hermForm Hm (s c • w) (s c • w) = (‖s c‖ ^ 2 : ℝ) * hermForm Hm w w := by
    simp only [hermForm, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← _root_.mul_assoc, Complex.star_def, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm (s c)]
  rw [this, Complex.re_ofReal_mul]
  ring
end GlobalTheory.CMCurveTest
