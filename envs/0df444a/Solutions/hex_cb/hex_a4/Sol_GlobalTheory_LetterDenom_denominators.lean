-- Prove2me | solution 1 for GlobalTheory.LetterDenom.denominators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:51:24.164032+00:00
-- url     : https://prove2.me/submissions/58458dda-dc76-424e-b4da-3bdf7ddc0f73

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Theorems.hex_e2.hex_02.Thm_GlobalTheory_LetterDenom_eval_arcDetR
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_LetterDenom_map_arcDetR
import Theorems.hex_82.hex_38.Thm_GlobalTheory_LetterDenom_arcDetR_ne_zero
import Theorems.hex_48.hex_e4.Thm_GlobalTheory_LetterDenom_isDomain_letter
import Theorems.hex_20.hex_9b.Thm_GlobalTheory_LetterDenom_algebraMap_letter_injective
import Theorems.hex_ee.hex_5e.Thm_GlobalTheory_LetterDenom_denominators_gen
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterDenom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable (Dw : Datum H) (V K : Type) [CommRing V] [IsDomain V] [Field K] {ϖ : V}
namespace GlobalTheory.LetterDenom
theorem _root_.solution (hϖ : ϖ ≠ 0) (φ : PowerSeries V →+* LaurentSeries K) (hφ : Function.Injective φ)
    (ψ : ArcSR Dw V ϖ →+* ArcS Dw K)
    (hψ : ψ.comp (algebraMap (MvPolynomial (ArcLt Dw) (PowerSeries V)) (ArcSR Dw V ϖ)) =
        (algebraMap (MvPolynomial (ArcLt Dw) (LaurentSeries K)) (ArcS Dw K)).comp (MvPolynomial.map φ))
    (f : ArcSR Dw V ϖ) (P : MvPolynomial (ArcLt Dw) (LaurentSeries K))
    (hP : algebraMap _ (ArcS Dw K) P = ψ f) :
    ∃ (N : ℕ) (G : MvPolynomial (ArcLt Dw) (PowerSeries V)),
      f * arcιR Dw V ϖ (PowerSeries.C (R := V) ϖ * PowerSeries.X) ^ N = algebraMap _ (ArcSR Dw V ϖ) G := by
  haveI := isDomain_letter Dw V hϖ
  have hinj := algebraMap_letter_injective Dw V hϖ
  have hD : arcDet Dw K ≠ 0 := by
    rw [← map_arcDetR Dw V K φ]
    exact fun h => arcDetR_ne_zero Dw V (MvPolynomial.map_injective φ hφ (h.trans (map_zero _).symm))
  have hinjL : Function.Injective (algebraMap (MvPolynomial (ArcLt Dw) (LaurentSeries K)) (ArcS Dw K)) :=
    IsLocalization.injective (M := Submonoid.powers (arcDet Dw K)) _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hD)
  exact denominators_gen (MvPolynomial.C (PowerSeries.C ϖ * PowerSeries.X)) (arcDetR Dw V) hinj _ hinjL _
    (eval_arcDetR Dw V) φ hφ ψ (fun B => RingHom.congr_fun hψ B) f P hP
end GlobalTheory.LetterDenom
