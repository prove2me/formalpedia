-- Prove2me | solution 1 for LastDigitPaper.Series.local_norm_le_two_mul_norm_term
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:47:05.60597+00:00
-- url     : https://prove2.me/submissions/38924023-781c-4792-9bd6-a99337eaa911

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs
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









































































end LastDigitPaper.Series


/-!
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction




























open LastDigitPaper.Series


lemma solution (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    ‖zetaLocal p s‖ ≤ 2 * ‖LSeries.term (fun n => (Λ n : ℂ)) s (p : ℕ)‖ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.pos.ne'
  have hA : 0 < ‖(p : ℂ) ^ s‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hp0))
  have hy : 2 ≤ ‖(p : ℂ) ^ s‖ := by
    have h' : 2 ≤ (‖(p : ℂ) ^ s‖⁻¹)⁻¹ := by
      apply le_inv_of_le_inv₀ (inv_pos.mpr hA)
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← norm_inv, ← Complex.cpow_neg]
      exact norm_prime_cpow_le_one_half p hs
    simpa using h'
  have hden : ‖(p : ℂ) ^ s‖ / 2 ≤ ‖(p : ℂ) ^ s - 1‖ := by
    have ht := norm_sub_norm_le ((p : ℂ) ^ s) (1 : ℂ)
    rw [norm_one] at ht
    linarith
  rw [zetaLocal, norm_div]
  have hden2 : 0 < ‖(p : ℂ) ^ s‖ / 2 := div_pos hA (by norm_num)
  calc
    _ ≤ ‖(Real.log (p : ℕ) : ℂ)‖ / (‖(p : ℂ) ^ s‖ / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hden2 hden
    _ = 2 * (‖(Real.log (p : ℕ) : ℂ)‖ * ‖(p : ℂ) ^ s‖⁻¹) := by
      field_simp [hA]
    _ = _ := by
      rw [LSeries.term_def, if_neg p.prop.ne_zero, vonMangoldt_apply_prime p.prop]
      simp [div_eq_mul_inv]
