-- Prove2me | Theorems.hex_20.hex_c9.Thm_WeierstrassEllipticZeta_fibre_spectrum_section_cost_bound
-- name    : WeierstrassEllipticZeta.fibre_spectrum_section_cost_bound
-- status  : Open
-- author  : @tomasz
-- created : 2026-09-23T00:50:57.295281+00:00
-- url     : https://prove2.me/theorems/20c959b0-26e4-411a-a320-5bf9e75b9ad6
-- title:
--   Geometric section-cost comparison with a degree-4n fibre spectrum
-- statement:
--   Prove the same uniform section-dimension comparison W_min*E_min<=C*dim(V_mn) under the original A.1 analytic hypotheses, with the following additional algebraic data available: a nonzero polynomial H of degree at most 4n, a distinct root set of cardinality at most 4n, and proof that every whole-fibre anchor outside the lattice has wp-value in that root set.
--
--   The constant is chosen before m,n,U,X,Q and H; it must be uniform in all of them. The cap function, its correctness hypothesis, the exact finite fibre-coordinate list Z, and the definitions of the minimum anchor weight and minimum chart cost are unchanged.
--
--   The complete spectrum theorem constructs this certificate from the original hypotheses. Conversely, the previous comparison implies this one by ignoring the certificate, with the same C. The remaining work is still the global geometric multiplicity/degree estimate, now with a finite, degree-bounded set of regular elliptic fibre values available. This statement does not turn the spectrum bound into a bound for Z.card, treat lattice anchors, or solve the line-anchor branch.
-- source:
--   Derived algebraic fibre bound for Senthil Kumar K (2026), Appendix A.2, https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/algebraic-independence-of-values-of-weierstrass-elliptic-and-zeta-functions/E91A8EEEB1F63536D95D1DE7D7DD47E2#app1. The degree-4n bound is derived here, not quoted from the paper. Fix a nonzero regular slice, retain the Weierstrass cubic, and reduce to A(x)+y*B(x), with deg A<=2n and deg B<=2n-2. The norm A(x)^2-(4*x^3-g2*x-g3)*B(x)^2 is nonzero by degree parity and has degree at most 4n. Every whole-fibre anchor off the lattice projects to a root. This replaces qualitative compact-region finiteness by a uniform bound on distinct wp-values, not on the coordinates b themselves. The global geometric cost estimate is still required, now with this annihilator certificate available; the reduction preserves C exactly.

import Definitions.hex_57.hex_51.Def_WeierstrassEllipticZeta_FirstChartSections
import Definitions.hex_5d.hex_7a.Def_WeierstrassEllipticZeta_MinimumChartCost
import Definitions.hex_e6.hex_31.Def_WeierstrassEllipticZeta_OptimalAnchorWeight
import Definitions.hex_27.hex_6d.Def_WeierstrassEllipticZeta_SparseLineAnchorGCD
import Definitions.hex_e5.hex_cd.Def_WeierstrassEllipticZeta_LineAnchorGCD
import Definitions.hex_f7.hex_eb.Def_WeierstrassEllipticZeta_FibreEnumeratedAnchors
import Mathlib.Algebra.Module.ZLattice.Basic
import Definitions.hex_5f.hex_33.Def_WeierstrassEllipticZeta_FiniteAnchorCandidates
import Definitions.hex_e0.hex_2d.Def_WeierstrassEllipticZeta_FiniteLocusCandidates
import Mathlib.RingTheory.MvPolynomial.Groebner
import Definitions.hex_85.hex_05.Def_WeierstrassEllipticZeta_ElementaryLocusSamples
import Definitions.hex_94.hex_93.Def_WeierstrassEllipticZeta_ElementaryLoci
import Definitions.hex_28.hex_0c.Def_WeierstrassEllipticZeta_CanonicalChartCost
import Definitions.hex_a0.hex_7c.Def_WeierstrassEllipticZeta_SectionJetEvaluation
import Definitions.hex_e1.hex_36.Def_TranscendenceTheory_PolynomialQuotientDegreeFiltration
import Definitions.hex_5e.hex_ef.Def_WeierstrassEllipticZeta_FiniteJetChartIdeals
import Definitions.hex_cb.hex_ae.Def_WeierstrassEllipticZeta_PunctualChartIdeals
import Definitions.hex_c4.hex_88.Def_WeierstrassEllipticZeta_FiniteChartZeroLocus
import Definitions.hex_ed.hex_ad.Def_WeierstrassEllipticZeta_ChartQuotientMultiplicity
import Definitions.hex_18.hex_3f.Def_TranscendenceTheory_FiniteAlgebraMultiplicityModel
import Definitions.hex_57.hex_51.Def_WeierstrassEllipticZeta_FirstChartSections
import Definitions.hex_70.hex_92.Def_WeierstrassEllipticZeta_CappedChartJets
import Definitions.hex_5a.hex_16.Def_WeierstrassEllipticZeta_FiniteChartJets
import Definitions.hex_e7.hex_48.Def_WeierstrassEllipticZeta_CubicChartBase
import Definitions.hex_72.hex_03.Def_WeierstrassEllipticZeta_FirstCubicChartBase
import Definitions.hex_b9.hex_8b.Def_WeierstrassEllipticZeta_GlobalChartBase
import Definitions.hex_70.hex_c3.Def_WeierstrassEllipticZeta_ChartOrbitBase
import Definitions.hex_20.hex_17.Def_WeierstrassEllipticZeta_ChartSelectionData
import Definitions.hex_8f.hex_81.Def_WeierstrassEllipticZeta_ChartProlongationData
import Definitions.hex_d4.hex_2d.Def_WeierstrassEllipticZeta_ChartPrimeMultiplicityData
import Definitions.hex_7f.hex_7e.Def_TranscendenceTheory_AnalyticOrbitMultiplicityData
import Definitions.hex_51.hex_f0.Def_TranscendenceTheory_MinimalPrimeMultiplicityData
import Definitions.hex_ef.hex_53.Def_TranscendenceTheory_IsolatedComponentMultiplicityData
import Definitions.hex_a6.hex_61.Def_TranscendenceTheory_PrimeMultiplicityData
import Definitions.hex_2c.hex_6d.Def_TranscendenceTheory_DifferentialMultiplicity
import Definitions.hex_5d.hex_0b.Def_TranscendenceTheory_LinearTranslationStabilizer
import Definitions.hex_60.hex_63.Def_TranscendenceTheory_GraphQuotientExtension
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_14.hex_cc.Def_WeierstrassEllipticZeta_SigmaDifferential
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Set.Card

open WeierstrassEllipticZeta
open scoped Pointwise
open TranscendenceTheory

open scoped Classical

theorem WeierstrassEllipticZeta.fibre_spectrum_section_cost_bound
    (L : PeriodPair) (D : EllipticSigmaDifferentialData L)
    (S : Fin 5 → ℂ → ℂ)
    (hS : ∀ j, AnalyticOnNhd ℂ (S j) Set.univ)
    (hS_value : ∀ z : ℂ, z ∉ L.lattice → ∀ j : Fin 5,
      S j z = D.sigma z ^ 3 * ![1, L.weierstrassP z, L.derivWeierstrassP z,
        weierstrassZeta L z,
        L.derivWeierstrassP z * weierstrassZeta L z + 2 * L.weierstrassP z ^ 2] j)
    (hS_ne : ∀ z : ℂ, ∃ j : Fin 5, S j z ≠ 0)
    (η : L.lattice →ₗ[ℤ] ℂ)
    (hη : ∀ ω : L.lattice, η ω = zetaQuasiPeriod L ω)
    (B : ℕ → ℕ)
    (hB : ∀ (m n : ℕ) (Q : MvPolynomial (Fin 7) ℂ),
      (∀ d ∈ Q.support, d 0 + d 1 = m ∧ d 2 + d 3 + d 4 + d 5 + d 6 = n) →
      ∀ (c : Fin 2) (T : ℕ), extensionChartJetIdeal L Q c T =
        extensionChartJetIdeal L Q c (min T (B (m + 2 * n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n U : ℕ,
      1 ≤ m → 1 ≤ n → 1 ≤ U → ∀ X : Finset ℂ,
      0 ∈ X → ∀ Q : MvPolynomial (Fin 7) ℂ,
        (∀ d ∈ Q.support, d 0 + d 1 = m ∧
          d 2 + d 3 + d 4 + d 5 + d 6 = n) →
        (fun z : ℂ => MvPolynomial.eval
          ![1, z, S 0 z, S 1 z, S 2 z, S 3 z, S 4 z] Q) ≠ 0 →
        (∀ v ∈ X + X + X, ∀ j : Fin 5, S j v ≠ 0 →
          ((3 * U + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt
            (fun z : ℂ => MvPolynomial.eval
              ![1, z, S 0 z / S j z, S 1 z / S j z,
                S 2 z / S j z, S 3 z / S j z, S 4 z / S j z] Q) v) →
        ∀ H : Polynomial ℂ, H ≠ 0 → H.natDegree ≤ 4 * n →
          H.roots.toFinset.card ≤ 4 * n →
          (∀ b : ℂ, b ∉ L.lattice → () ∈ fibreAnchorChoices S Q m n b →
            L.weierstrassP b ∈ H.roots.toFinset) →
        ∀ Z : Finset ℂ,
          (∀ b : ℂ, b ∈ Z ↔
            (b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖) ∧
              () ∈ fibreAnchorChoices S Q m n b) →
          (((minimumAnchorWeight L.lattice η X S Q m n
            {b : ℂ | b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖} Z *
            minimumChartCost L S Q (B (m + 2 * n)) U X : ℕ) : ℝ) ≤
              C * (Module.finrank ℂ (firstChartSectionSpace L m n) : ℝ)) := by sorry
