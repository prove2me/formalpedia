-- Prove2me | solution 2 for R30_wheel_iff
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:03:17.27939+00:00
-- url     : https://prove2.me/submissions/f6712653-b370-4f6e-8103-4393c25c8143

import Mathlib
import Definitions.hex_0d.hex_9e.Def_Paper_Defs_Defs
import Theorems.hex_e6.hex_03.Thm_PrimeEndings_Digits_R2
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
# Wheels and finite residue computations (R30–R36)
-/

open PrimeEndings.Wheel30




























/-!
# Wheels and finite residue computations (R30–R36)
-/

open PrimeEndings.Wheel30





theorem solution (n : ℕ) : survives n ↔ Nat.Coprime n 30 := by
  unfold survives
  constructor
  · rintro ⟨hd, h3⟩
    have hc10 : Nat.Coprime n 10 := (PrimeEndings.Digits.R2 n).1 hd
    have hc2 : Nat.Coprime n 2 :=
      Nat.Coprime.coprime_dvd_right (show 2 ∣ 10 by norm_num) hc10
    have hc5 : Nat.Coprime n 5 :=
      Nat.Coprime.coprime_dvd_right (show 5 ∣ 10 by norm_num) hc10
    have hd3 : ¬ 3 ∣ n := by simpa [Nat.dvd_iff_mod_eq_zero] using h3
    have hc3 : Nat.Coprime n 3 :=
      Nat.coprime_comm.mp ((Nat.prime_three.coprime_iff_not_dvd).2 hd3)
    have hc15 : Nat.Coprime n 15 := Nat.Coprime.mul_right hc3 hc5
    have hc30 : Nat.Coprime n (2 * 15) := Nat.Coprime.mul_right hc2 hc15
    norm_num at hc30 ⊢
    exact hc30
  · intro hc
    have hc10 : Nat.Coprime n 10 :=
      Nat.Coprime.coprime_dvd_right (show 10 ∣ 30 by norm_num) hc
    have hc3 : Nat.Coprime n 3 :=
      Nat.Coprime.coprime_dvd_right (show 3 ∣ 30 by norm_num) hc
    refine ⟨(PrimeEndings.Digits.R2 n).2 hc10, ?_⟩
    have hd3 : ¬ 3 ∣ n :=
      (Nat.prime_three.coprime_iff_not_dvd).1 (Nat.coprime_comm.mp hc3)
    simpa [Nat.dvd_iff_mod_eq_zero] using hd3
