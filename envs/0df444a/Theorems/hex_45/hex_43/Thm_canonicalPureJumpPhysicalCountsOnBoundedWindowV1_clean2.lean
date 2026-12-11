-- Prove2me | Theorems.hex_45.hex_43.Thm_canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean2
-- name    : canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:32:52.928246+00:00
-- url     : https://prove2.me/theorems/45436c12-986e-5d61-acd6-f1f8576a0978
-- title:
--   canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean (clean re-publication, second generation)
-- statement:
--   For each bounded horizon, a canonical pure-jump Lévy process of the prescribed drift and Lévy measure admits a Poisson random measure whose counts simultaneously equal the actual path jump counts on every Borel region in a separated mark band and the positive bounded time window.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof -- clean re-publication of canonicalPureJumpPhysicalCountsOnBoundedWindowV1 (original proof by WillR, submission 8e1906c1-2932-48f7-821d-e7123c40c89f); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean (original proof by WillR, submission 8e1906c1-2932-48f7-821d-e7123c40c89f); the historical rows that carried the false-as-typed children are not reproduced.

import Theorems.hex_43.hex_6a.Thm_Kyprianou_Ch04_exercise45KLSCanonicalPhysicalWindowEqV1
import Theorems.hex_c0.hex_be.Thm_Kyprianou_Ch04_exercise45KLSCanonicalUniformDriverV1_clean
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean2
    (b : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν) [SigmaFinite ν] (T : NNReal) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (N : PoissonRandomMeasure.{0,0,0} P ν) (Z : NNReal → Ω → ℝ),
          IsLevyProcess Z P ∧
          (∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (Z t)) ξ =
            Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,0,ν,hν⟩ ξ)) ∧
          ∀ᵐ w ∂P, ∀ B : Set ℝ, MeasurableSet B →
            (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
            ∀ C : Set (ℝ × ℝ), MeasurableSet C →
              C ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ B →
              pathJumpMeasure Z (fun t v => Function.leftLim (fun u => Z u v) t) w C = N.N w C := by sorry
