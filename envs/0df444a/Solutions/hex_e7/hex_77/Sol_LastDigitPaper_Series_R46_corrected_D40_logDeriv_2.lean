-- Prove2me | solution 2 for LastDigitPaper.Series.R46_corrected_D40_logDeriv
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:55:14.538601+00:00
-- url     : https://prove2.me/submissions/8a54c5de-26ae-4d74-9033-f6e3e138223e

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs
import Theorems.hex_5e.hex_fd.Thm_LastDigitPaper_Series_D10_eq_D40_add_local_three
import Theorems.hex_1b.hex_32.Thm_LastDigitPaper_Series_DAll_eq_D10_add_local_two_five
import Theorems.hex_cf.hex_32.Thm_LastDigitPaper_Series_DAll_eq_logDeriv_zeta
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
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction

namespace LastDigitPaper.Series











































/-- The logarithmic generating function for `D10`, including the local terms at 2 and 5
only. The paper's `D40`, which also removes 3, is treated below. -/
theorem D10_logDeriv {s : ℂ} (hs : 1 < s.re) :
    D10 s = - deriv riemannZeta s / riemannZeta s -
      (Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) -
      (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1) := by
  have h := DAll_eq_D10_add_local_two_five hs
  rw [DAll_eq_logDeriv_zeta hs] at h
  rw [show zetaLocal ⟨2, by norm_num⟩ s = (Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) by rfl,
    show zetaLocal ⟨5, by norm_num⟩ s = (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1) by rfl] at h
  linear_combination -h





























end LastDigitPaper.Series


/-!
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction






















































open LastDigitPaper.Series


theorem solution {s : ℂ} (hs : 1 < s.re) :
    D40 s = - deriv riemannZeta s / riemannZeta s -
      (Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) -
      (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) -
      (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1) := by
  have h := D10_logDeriv hs
  have hsplit := D10_eq_D40_add_local_three hs
  rw [show zetaLocal ⟨3, by norm_num⟩ s =
    (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) by rfl] at hsplit
  linear_combination h - hsplit
