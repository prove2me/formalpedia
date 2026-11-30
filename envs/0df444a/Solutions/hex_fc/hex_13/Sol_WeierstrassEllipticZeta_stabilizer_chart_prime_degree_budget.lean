-- Prove2me | solution 1 for WeierstrassEllipticZeta.stabilizer_chart_prime_degree_budget
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-09-20T19:44:56.113986+00:00
-- url     : https://prove2.me/submissions/c0f977f6-b72c-4abf-8f00-09910c9f6265
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic
import Theorems.hex_d1.hex_a6.Thm_TranscendenceTheory_differential_prolongation_component_persistence
import Theorems.hex_ee.hex_a4.Thm_WeierstrassEllipticZeta_stabilizer_prolongation_component_degree_budget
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
    (hη : ∀ ω : L.lattice, η ω = zetaQuasiPeriod L ω) :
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
        ∃ (W : Set (Fin 3 → ℂ)) (b : ℕ), W.Nonempty ∧
          (∀ w ∈ W,
            MvPolynomial.eval ![1, w 0, S 0 (w 1), S 1 (w 1), S 2 (w 1),
              S 3 (w 1) + w 2 * S 0 (w 1), S 4 (w 1) + w 2 * S 2 (w 1)] Q = 0) ∧
          b ≤ 2 ∧
          ∃ e : GraphExtensionGroup L.lattice η ⧸ linearTranslationImage L.lattice η W → ℕ,
            (∀ c ∈ X.image (fun z => (linearTranslationImage L.lattice η W).mkQ
              (extensionCurve L.lattice η z)), Nonempty (ChartPrimeMultiplicityData L S Q U (e c))) ∧
            (∑ c ∈ X.image (fun z => (linearTranslationImage L.lattice η W).mkQ
                (extensionCurve L.lattice η z)), (e c : ℝ)) ≤
              C * (if (∀ v ∈ linearTranslationDirections W, v 0 = 0) then (m : ℝ) else 1) *
                (n : ℝ) ^ b := by
  classical
  obtain ⟨C, hC, hbudget⟩ := stabilizer_prolongation_component_degree_budget L D S
    hS hS_value hS_ne η hη
  refine ⟨C, hC, ?_⟩
  intro m n U hm hn hU X h0 Q hQ hne hhigh
  obtain ⟨W, b, hW, hWQ, hb, e, hcomponents, hsum⟩ :=
    hbudget m n U hm hn hU X h0 Q hQ hne hhigh
  refine ⟨W, b, hW, hWQ, hb, e, ?_, hsum⟩
  intro c hc
  obtain ⟨w⟩ := hcomponents c hc
  have H := differential_prolongation_component_persistence
    ℂ (MvPolynomial (Fin 4) ℂ) (extensionChartDerivation L.g₂ L.g₃ w.chart) w.base
  exact ⟨{
    chart := w.chart
    z := w.z
    chart_ne := w.chart_ne
    I := differentialProlongation (extensionChartDerivation L.g₂ L.g₃ w.chart)
      w.base w.stage
    p := w.p
    minimal := w.minimal_start
    normalized_mem := w.normalized_mem
    point_on_prime := w.point_on_prime
    jets := (H.2.2 w.stage U w.p w.minimal_start).mp w.minimal_end
    length_le := w.length_le
  }⟩

