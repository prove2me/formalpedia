-- Prove2me | solution 1 for LastDigitPaper.Moments.cpow_eq_one_iff_sievePrime
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T16:46:05.703654+00:00
-- url     : https://prove2.me/submissions/bfbce57c-6bc0-4595-b722-3f903f5b4256

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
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
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical

namespace LastDigitPaper.Moments

open LastDigitPaper.Series LastDigitPaper.Contour













lemma log_natCast_sievePrime {p : ℕ} (_hp : IsSievePrime p) :
    Complex.log (p : ℂ) = (Real.log p : ℂ) := by
  have hp0 : 0 ≤ (p : ℝ) := by positivity
  have heq := Complex.ofReal_log (x := (p : ℝ)) hp0
  rw [Complex.ofReal_natCast] at heq
  exact heq.symm

lemma log_sievePrime_ne_zero {p : ℕ} (hp : IsSievePrime p) : (Real.log p : ℂ) ≠ 0 := by
  have hp1 : (1 : ℝ) < p := by
    have hp1 : 1 < p := by simp only [IsSievePrime] at hp; omega
    exact_mod_cast hp1
  exact_mod_cast (Real.log_pos hp1).ne'































































































































end LastDigitPaper.Moments


/-!
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical


open LastDigitPaper.Series LastDigitPaper.Contour





















open LastDigitPaper.Moments

lemma solution {p : ℕ} (hp : IsSievePrime p) (s : ℂ) :
    (p : ℂ) ^ s = 1 ↔ ∃ k : ℤ, s = correctionPoint p k := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have hp' : 0 < p := by simp only [IsSievePrime] at hp; omega
    exact_mod_cast hp'.ne'
  have hlog : Complex.log (p : ℂ) ≠ 0 := by
    rw [log_natCast_sievePrime hp]
    exact log_sievePrime_ne_zero hp
  constructor
  · intro h
    rw [Complex.cpow_def_of_ne_zero hp0] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k, ?_⟩
    rw [correctionPoint, ← log_natCast_sievePrime hp]
    apply (eq_div_iff hlog).mpr
    calc
      s * Complex.log (p : ℂ) = Complex.log (p : ℂ) * s := by ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
  · rintro ⟨k, rfl⟩
    rw [Complex.cpow_def_of_ne_zero hp0]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨k, ?_⟩
    rw [log_natCast_sievePrime hp]
    dsimp [correctionPoint]
    calc
      (Real.log p : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) /
          (Real.log p : ℂ)) =
          ((Real.log p : ℂ) / (Real.log p : ℂ)) *
            (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
        rw [div_self (log_sievePrime_ne_zero hp), one_mul]
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
