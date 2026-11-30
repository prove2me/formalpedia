-- Prove2me | solution 1 for GlobalTheory.CMCurveTest.two_smul_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:05.551057+00:00
-- url     : https://prove2.me/submissions/31c7d194-8751-4e37-8b2a-083dc5031df4

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Theorems.hex_f8.hex_f3.Thm_GlobalTheory_CMCurveTest_isLieNormSq_scaleVec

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
    (h : IsLieNormSq P v s r) : IsLieNormSq P (scaleVec 2 v) s (4 * r) ∧ IsLieNormSq P (scaleVec 0 v) s 0 := by
  have h2 := isLieNormSq_scaleVec h 2
  have h0 := isLieNormSq_scaleVec h 0
  rw [map_ofNat, Complex.norm_ofNat] at h2
  rw [map_zero, norm_zero] at h0
  norm_num at h2 h0
  exact ⟨h2, h0⟩
end GlobalTheory.CMCurveTest
