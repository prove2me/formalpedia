-- Prove2me | solution 1 for UniversalVanishing.Normalization.zeroTerm_norm_le_sqrt_of_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:40:13.37338+00:00
-- url     : https://prove2.me/submissions/a56490b6-4586-4019-a386-10ebf7d54e29

import Mathlib
import Definitions.hex_17.hex_3f.Def_UniversalVanishing_ExplicitFormula_Defs
import Definitions.hex_4e.hex_34.Def_UniversalVanishing_ExplicitWindowFinset_Defs
import Definitions.hex_cd.hex_0a.Def_ZeroCriteria_Defs
import Theorems.hex_26.hex_16.Thm_UniversalVanishing_Normalization_nontrivialZero_ne_zero
import Theorems.hex_f3.hex_a6.Thm_UniversalVanishing_Normalization_zeroTerm_norm_le_sqrt_of_re_eq_half
import Theorems.hex_b9.hex_d7.Thm_ZeroCriteria_onCriticalLine_of_riemannHypothesis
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
# Normalization lemmas and individual zero-term estimates

All results here are constructive consequences of the zero-window definitions
and established Chebyshev facts.  E4/E5 are not used.
-/

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev Classical

namespace UniversalVanishing.Normalization

open ZeroCriteria UniversalVanishing.ExplicitFormula













end UniversalVanishing.Normalization


/-!
# Normalization lemmas and individual zero-term estimates

All results here are constructive consequences of the zero-window definitions
and established Chebyshev facts.  E4/E5 are not used.
-/

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev Classical


open ZeroCriteria UniversalVanishing.ExplicitFormula











open UniversalVanishing.Normalization


lemma solution
    (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ : NontrivialZero riemannZeta ρ) :
    ‖zeroTerm x ρ‖ ≤ 2 * (analyticOrderNatAt riemannZeta ρ : ℝ) * Real.sqrt x := by
  exact zeroTerm_norm_le_sqrt_of_re_eq_half hx
    (onCriticalLine_of_riemannHypothesis hRH ρ hρ) (nontrivialZero_ne_zero hρ)
