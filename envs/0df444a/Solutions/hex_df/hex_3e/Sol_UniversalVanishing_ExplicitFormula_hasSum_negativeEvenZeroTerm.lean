-- Prove2me | solution 1 for UniversalVanishing.ExplicitFormula.hasSum_negativeEvenZeroTerm
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:08:54.639599+00:00
-- url     : https://prove2.me/submissions/fcae3d23-35c6-4ed4-9328-e4ac11903be6

import Mathlib
import Definitions.hex_4f.hex_24.Def_UniversalVanishing_ExplicitTerms_Defs
namespace LastDigitPaper
end LastDigitPaper
namespace PrimeEndings
end PrimeEndings
namespace UniversalVanishing
end UniversalVanishing
namespace ZeroCriteria
end ZeroCriteria
namespace analyticOrderAt
end analyticOrderAt
namespace prime_mod30
end prime_mod30
namespace primesSpec
end primesSpec
namespace LastDigitPaper.Contour
end LastDigitPaper.Contour
namespace LastDigitPaper.Moments
end LastDigitPaper.Moments
namespace LastDigitPaper.Series
end LastDigitPaper.Series
namespace LastDigitPaper.Zeta
end LastDigitPaper.Zeta
namespace PrimeEndings.Digits
end PrimeEndings.Digits
namespace PrimeEndings.Wheel30
end PrimeEndings.Wheel30
namespace PrimeEndings.ZetaBridge
end PrimeEndings.ZetaBridge
namespace UniversalVanishing.ContourBounds
end UniversalVanishing.ContourBounds
namespace UniversalVanishing.ExplicitFormula
end UniversalVanishing.ExplicitFormula
namespace UniversalVanishing.Normalization
end UniversalVanishing.Normalization
namespace UniversalVanishing.PrimeConnections
end UniversalVanishing.PrimeConnections
namespace ZeroCriteria.onCriticalLine_of_riemannHypothesis
end ZeroCriteria.onCriticalLine_of_riemannHypothesis
namespace LastDigitPaper.Contour.ClosedRectangle
end LastDigitPaper.Contour.ClosedRectangle
namespace LastDigitPaper.Contour.IsSievePrime
end LastDigitPaper.Contour.IsSievePrime
namespace LastDigitPaper.Contour.OpenRectangle
end LastDigitPaper.Contour.OpenRectangle
namespace LastDigitPaper.Contour.correctionPoint
end LastDigitPaper.Contour.correctionPoint
namespace LastDigitPaper.Contour.twoPiIInv
end LastDigitPaper.Contour.twoPiIInv
namespace LastDigitPaper.Moments.Admissibility
end LastDigitPaper.Moments.Admissibility
namespace LastDigitPaper.Moments.D40Continuation
end LastDigitPaper.Moments.D40Continuation
namespace LastDigitPaper.Moments.auxiliary
end LastDigitPaper.Moments.auxiliary
namespace LastDigitPaper.Moments.auxiliaryCorrectionIndices
end LastDigitPaper.Moments.auxiliaryCorrectionIndices
namespace LastDigitPaper.Moments.factor
end LastDigitPaper.Moments.factor
namespace LastDigitPaper.Moments.finiteD40
end LastDigitPaper.Moments.finiteD40
namespace LastDigitPaper.Moments.principalPoles
end LastDigitPaper.Moments.principalPoles
namespace LastDigitPaper.Moments.residuePoles
end LastDigitPaper.Moments.residuePoles
namespace LastDigitPaper.Series.copLambda
end LastDigitPaper.Series.copLambda
namespace LastDigitPaper.Series.residueD
end LastDigitPaper.Series.residueD
namespace LastDigitPaper.Series.zetaLocal
end LastDigitPaper.Series.zetaLocal
namespace PrimeEndings.Wheel30.survives
end PrimeEndings.Wheel30.survives
namespace UniversalVanishing.ExplicitFormula.normalizedPsi
end UniversalVanishing.ExplicitFormula.normalizedPsi
namespace UniversalVanishing.ExplicitFormula.zeroTerm
end UniversalVanishing.ExplicitFormula.zeroTerm
namespace UniversalVanishing.PrimeConnections.coprimePsi
end UniversalVanishing.PrimeConnections.coprimePsi
namespace UniversalVanishing.PrimeConnections.psiSelect
end UniversalVanishing.PrimeConnections.psiSelect
namespace UniversalVanishing.PrimeConnections.residuePsi
end UniversalVanishing.PrimeConnections.residuePsi
namespace UniversalVanishing.PrimeConnections.truncatedD10
end UniversalVanishing.PrimeConnections.truncatedD10
namespace UniversalVanishing.PrimeConnections.truncatedResidueD
end UniversalVanishing.PrimeConnections.truncatedResidueD
namespace LastDigitPaper.Moments.Admissibility.correctionIndexSet
end LastDigitPaper.Moments.Admissibility.correctionIndexSet
namespace LastDigitPaper.Moments.Admissibility.correctionIndices
end LastDigitPaper.Moments.Admissibility.correctionIndices

/-!
# Zero-window decomposition and negative-even zero terms

These lemmas extend the finite zero-window API and sum the elementary geometric
series arising from the negative-even zeros.  They use neither E4/E5 nor RH.
-/

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev Classical

namespace UniversalVanishing.ExplicitFormula

open ZeroCriteria



















end UniversalVanishing.ExplicitFormula


/-!
# Zero-window decomposition and negative-even zero terms

These lemmas extend the finite zero-window API and sum the elementary geometric
series arising from the negative-even zeros.  They use neither E4/E5 nor RH.
-/

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev Classical


open ZeroCriteria













open UniversalVanishing.ExplicitFormula


lemma solution {x : ℝ} (hx : 1 < x) :
    HasSum (negativeEvenZeroTerm x)
      (-(1 / 2 : ℝ) * Real.log (1 - x ^ (-2 : ℝ))) := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hq1 : x ^ (-2 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x ^ (-2 : ℝ)| < 1 by rwa [abs_of_pos hq0])
  have h := HasSum.mul_left (1 / 2 : ℝ) hlog
  have hfun : negativeEvenZeroTerm x = fun n : ℕ =>
      (1 / 2 : ℝ) * ((x ^ (-2 : ℝ)) ^ (n + 1) / ((n : ℝ) + 1)) := by
    funext n
    unfold negativeEvenZeroTerm
    have hpow : x ^ (-2 * ((n : ℝ) + 1)) = (x ^ (-2 : ℝ)) ^ (n + 1) := by
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_mul_natCast hx0.le (-2) (n + 1)
    rw [hpow]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hfun]
  simpa only [mul_neg, neg_mul] using h
