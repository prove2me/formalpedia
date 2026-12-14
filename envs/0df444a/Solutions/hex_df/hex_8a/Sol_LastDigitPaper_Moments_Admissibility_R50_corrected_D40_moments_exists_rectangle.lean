-- Prove2me | solution 1 for LastDigitPaper.Moments.Admissibility.R50_corrected_D40_moments_exists_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:49:11.351969+00:00
-- url     : https://prove2.me/submissions/353e5ff2-0841-4d9d-8b88-688ec73a233c

import Mathlib
import Definitions.hex_74.hex_9e.Def_Paper_AdmissibilityFiniteIndices_Defs
import Definitions.hex_77.hex_c6.Def_Paper_Admissibility_Defs
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_bc.hex_7b.Thm_LastDigitPaper_Moments_Admissibility_exists_admissible_moment_rectangle
import Theorems.hex_66.hex_a6.Thm_LastDigitPaper_Moments_Admissibility_mem_correctionIndices
import Theorems.hex_87.hex_40.Thm_LastDigitPaper_Moments_Admissibility_mem_zeroIndices
import Theorems.hex_6a.hex_81.Thm_LastDigitPaper_Moments_R50_corrected_D40_moments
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


theorem solution {ρ : ℂ}
    (hleft : 1 / 2 < ρ.re) (hright : ρ.re < 1) (j : ℕ) :
    ∃ z w : ℂ, ρ ∈ OpenRectangle z w ∧
      (riemannZeta ρ = 0 → ρ ∈ zeroIndices z w) ∧
      moment (correctionIndices z w) z w j =
        ∑ x ∈ zeroIndices z w, (analyticOrderNatAt riemannZeta x : ℂ) * x ^ j := by
  obtain ⟨z, w, hzw, _hbounds, hρ, hB, hmem⟩ := exists_admissible_moment_rectangle hleft hright
  refine ⟨z, w, hρ, hmem, ?_⟩
  apply R50_corrected_D40_moments hzw
      (fun p k => mem_correctionIndices) (fun x => mem_zeroIndices) hB j
