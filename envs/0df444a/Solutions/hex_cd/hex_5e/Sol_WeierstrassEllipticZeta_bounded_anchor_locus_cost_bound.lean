-- Prove2me | solution 1 for WeierstrassEllipticZeta.bounded_anchor_locus_cost_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-09-22T16:23:00.644834+00:00
-- url     : https://prove2.me/submissions/01a2b3c3-37b9-4b90-944e-d70b99c10ffc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_80.hex_7d.Thm_WeierstrassEllipticZeta_finite_fibre_anchor_enumeration
import Theorems.hex_0d.hex_89.Thm_WeierstrassEllipticZeta_fibre_enumerated_locus_cost_bound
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
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

open WeierstrassEllipticZeta
open scoped Pointwise
open TranscendenceTheory

open scoped Classical



noncomputable section
namespace WeierstrassEllipticZeta

theorem compact_anchor_region (L : PeriodPair) :
    IsCompact {b : ℂ | b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖} ∧
      (0 : ℂ) ∈ {b : ℂ | b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖} := by
  refine ⟨L.basis.parallelepiped.isCompact.inter_right
    (isClosed_le continuous_norm continuous_const), ?_⟩
  constructor
  · change (0 : ℂ) ∈ _root_.parallelepiped L.basis
    rw [mem_parallelepiped_iff]
    exact ⟨0, by simp, by simp⟩
  · simpa using add_nonneg (norm_nonneg L.ω₁) (norm_nonneg L.ω₂)

end WeierstrassEllipticZeta

theorem solution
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
        ∃ b : ℂ, b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖ ∧
          ∃ a : FiniteAnchorCandidate L.lattice η X S Q m n b,
          ∃ (c : Fin 2) (z : ℂ), z ∈ X + X + X ∧
            S (extensionChartDenominator c) z ≠ 0 ∧
            (((X.image (elementaryPeriodKernel L.lattice η
              (candidateLocusShape L.lattice η X
                (anchorCandidateLocus L.lattice η X S Q m n b a))).mkQ).card *
              cappedChartCost L S Q (B (m + 2 * n)) U c z : ℕ) : ℝ) ≤
              C * (((elementaryDegree (candidateLocusShape L.lattice η X
                (anchorCandidateLocus L.lattice η X S Q m n b a)) m + 1) *
                n ^ 2 : ℕ) : ℝ) := by
  classical
  obtain ⟨C, hC, hcert⟩ := fibre_enumerated_locus_cost_bound L D S
    hS hS_value hS_ne η hη B hB
  refine ⟨C, hC, ?_⟩
  intro m n U hm hn hU X h0 Q hQ hne hhigh
  have hregion := compact_anchor_region L
  have henumerate := finite_fibre_anchor_enumeration L.lattice η X S hS Q m n hQ hne
    {b : ℂ | b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖} hregion.1 hregion.2
  obtain ⟨Z, hZ⟩ := henumerate.1
  have hequiv := henumerate.2 Z hZ (fun k : FiniteLocusCandidate L.lattice X =>
∃ (c : Fin 2) (z : ℂ), z ∈ X + X + X ∧
            S (extensionChartDenominator c) z ≠ 0 ∧
            (((X.image (elementaryPeriodKernel L.lattice η
              (candidateLocusShape L.lattice η X
                (k))).mkQ).card *
              cappedChartCost L S Q (B (m + 2 * n)) U c z : ℕ) : ℝ) ≤
              C * (((elementaryDegree (candidateLocusShape L.lattice η X
                (k)) m + 1) *
                n ^ 2 : ℕ) : ℝ))
  obtain ⟨b, hb, a, ha⟩ := hequiv.mpr
    (hcert m n U hm hn hU X h0 Q hQ hne hhigh Z hZ)
  exact ⟨b, hb.1, hb.2, a, ha⟩

