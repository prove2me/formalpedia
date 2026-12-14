-- Prove2me | solution 1 for LastDigitPaper.Moments.Admissibility.finite_closedRectangle_correction_zeros
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:11:38.005452+00:00
-- url     : https://prove2.me/submissions/d9016b7d-2ea1-409b-8ce5-6a9e597a62a8

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_09.hex_8b.Thm_LastDigitPaper_Moments_Admissibility_finite_closedRectangle_factor_zeros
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
# Finite data and admissible rectangles for the corrected moments

This module supplies finite zero/correction-index lists from isolated zeros.  Its
rectangle construction avoids every relevant singularity on a bounded closed
rectangle, without a numerical perturbation or a zero-free assumption.
-/

open Complex Filter Set
open scoped Topology Interval Classical

namespace LastDigitPaper.Moments.Admissibility

open LastDigitPaper.Moments LastDigitPaper.Contour







































end LastDigitPaper.Moments.Admissibility


/-!
# Finite data and admissible rectangles for the corrected moments

This module supplies finite zero/correction-index lists from isolated zeros.  Its
rectangle construction avoids every relevant singularity on a bounded closed
rectangle, without a numerical perturbation or a zero-free assumption.
-/

open Complex Filter Set
open scoped Topology Interval Classical


open LastDigitPaper.Moments LastDigitPaper.Contour











open LastDigitPaper.Moments.Admissibility

lemma solution {C : Set ℂ} (hC : IsCompact C) :
    {x ∈ C | ∃ p k, IsSievePrime p ∧ factor (p, k) x = 0}.Finite := by
  have h2 := finite_closedRectangle_factor_zeros (p := 2) (k := 0) (by decide) hC
  have h3 := finite_closedRectangle_factor_zeros (p := 3) (k := 0) (by decide) hC
  have h5 := finite_closedRectangle_factor_zeros (p := 5) (k := 0) (by decide) hC
  have hunion := h2.union (h3.union h5)
  apply hunion.subset
  rintro x ⟨hx, p, k, hp, hzero⟩
  rcases hp with rfl | rfl | rfl
  · exact Or.inl ⟨hx, hzero⟩
  · exact Or.inr (Or.inl ⟨hx, by simpa [factor] using hzero⟩)
  · exact Or.inr (Or.inr ⟨hx, by simpa [factor] using hzero⟩)
