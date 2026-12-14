-- Prove2me | solution 2 for LastDigitPaper.Series.DAll_eq_logDeriv_zeta
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:44:36.162655+00:00
-- url     : https://prove2.me/submissions/18b9e775-6d92-4790-8171-a6d328422af8

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs
import Theorems.hex_98.hex_98.Thm_LastDigitPaper_Series_geometric_local
import Theorems.hex_ab.hex_3c.Thm_LastDigitPaper_Zeta_R38_logDeriv_zeta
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

























/-- A prime-local term in the unrestricted zeta sum's power expansion. -/
lemma plainLambda_primePow (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    LSeries.term (fun n => (Λ n : ℂ)) s (p ^ (k + 1)) =
      (Real.log (p : ℕ) : ℂ) * (((p : ℂ) ^ (-s)) ^ (k + 1)) := by
  have hne : (p : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) p.prop.ne_zero
  rw [LSeries.term_def, if_neg hne]
  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.prop]
  have hpow : ((↑((p : ℕ) ^ (k + 1)) : ℂ) ^ s) = ((p : ℂ) ^ s) ^ (k + 1) := by
    rw [Nat.cast_pow]
    exact (natCast_cpow_natCast_mul (p : ℕ) (k + 1) s).symm.trans
      (Complex.cpow_nat_mul (p : ℂ) (k + 1) s)
  rw [div_eq_mul_inv, hpow, ← inv_pow, ← Complex.cpow_neg]















































end LastDigitPaper.Series


/-!
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction
































open LastDigitPaper.Series


theorem solution {s : ℂ} (hs : 1 < s.re) :
    DAll s = - deriv riemannZeta s / riemannZeta s := by
  rw [← LastDigitPaper.Zeta.R38_logDeriv_zeta hs]
  unfold DAll
  simp only [LSeries]
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers
    (LSeriesSummable_vonMangoldt hs) (by
      intro n hn
      rw [Function.mem_support, LSeries.term_def] at hn
      by_contra hnp
      apply hn
      have hn0 : n ≠ 0 := by
        intro hn0
        subst n
        apply hn
        simp
      rw [if_neg hn0]
      have hz : (Λ n : ℝ) = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
      have hzC : (Λ n : ℂ) = 0 := by exact_mod_cast hz
      simp [hzC])]
  refine tsum_congr (fun p => ?_)
  simp only [plainLambda_primePow]
  exact (geometric_local p hs).symm
