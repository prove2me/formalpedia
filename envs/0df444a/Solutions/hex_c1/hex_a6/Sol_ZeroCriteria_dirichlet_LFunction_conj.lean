-- Prove2me | solution 1 for ZeroCriteria.dirichlet_LFunction_conj
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:42:13.067496+00:00
-- url     : https://prove2.me/submissions/f9291c61-6082-40c2-82e5-06469725d6a4

import Mathlib
import Theorems.hex_3d.hex_27.Thm_ZeroCriteria_dirichlet_LFunction_conj_of_one_lt_re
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
# Right-half-strip criteria for RH and Dirichlet GRH

The target proved below is an equivalence between absence of zeros in every
rectangle inside the right half critical strip and every nontrivial zero lying
on the critical line. It is a criterion, not a proof of RH or GRH.
-/

namespace ZeroCriteria






























































end ZeroCriteria













/-!
# Right-half-strip criteria for RH and Dirichlet GRH

The target proved below is an equivalence between absence of zeros in every
rectangle inside the right half critical strip and every nontrivial zero lying
on the critical line. It is a criterion, not a proof of RH or GRH.
-/






































open ZeroCriteria


lemma solution {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    starRingEnd ℂ (DirichletCharacter.LFunction χ s) =
      DirichletCharacter.LFunction χ⁻¹ (starRingEnd ℂ s) := by
  have hL : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ
      (DirichletCharacter.LFunction χ (starRingEnd ℂ z))) {1}ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_compl_singleton
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_star_conj_iff.mpr
    exact DirichletCharacter.differentiableAt_LFunction χ (starRingEnd ℂ z)
      (by
        apply Or.inl
        intro heq
        have := congrArg (starRingEnd ℂ) heq
        exact hz (by simpa using this))
  have hR : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ⁻¹) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (DirichletCharacter.differentiableAt_LFunction χ⁻¹ z
        (Or.inl hz)).differentiableWithinAt) isOpen_compl_singleton
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  have hresult := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (𝕜 := ℂ) (f := fun z ↦ starRingEnd ℂ
      (DirichletCharacter.LFunction χ (starRingEnd ℂ z)))
    (g := DirichletCharacter.LFunction χ⁻¹) hL hR hpc
    (show (2 : ℂ) ∈ {1}ᶜ by simp) (by
      have hnhds : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hnhds] with z hz
      have h := dirichlet_LFunction_conj_of_one_lt_re χ (s := starRingEnd ℂ z) (by simpa using hz)
      rw [starRingEnd_apply, Complex.conj_conj] at h
      exact h)
  have hsbar : starRingEnd ℂ s ≠ 1 := by
    intro heq
    apply hs
    have hre := congrArg (starRingEnd ℂ) heq
    simpa using hre
  have h := hresult (x := starRingEnd ℂ s) hsbar
  change starRingEnd ℂ (DirichletCharacter.LFunction χ
    (starRingEnd ℂ (starRingEnd ℂ s))) = DirichletCharacter.LFunction χ⁻¹ (starRingEnd ℂ s) at h
  rw [Complex.conj_conj] at h
  exact h
