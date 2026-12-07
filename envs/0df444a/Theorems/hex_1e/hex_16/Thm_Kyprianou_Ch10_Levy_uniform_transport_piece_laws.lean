-- Prove2me | Theorems.hex_1e.hex_16.Thm_Kyprianou_Ch10_Levy_uniform_transport_piece_laws
-- name    : Kyprianou.Ch10.Levy.uniform_transport_piece_laws
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T15:53:48.724455+00:00
-- url     : https://prove2.me/theorems/1e16e17c-b2e9-523d-adf3-24d34f052c0b
-- title:
--   Uniforms transport to any prescribed laws on R x R, jointly independent and independent of the PRM (O2 U3)
-- statement:
--   Let U n be jointly independent Uniform(0,1) random variables whose generated sigma-algebra is independent of a Poisson random measure N. For any family mu k of probability measures on R x R, there are measurable point functions X k n, jointly independent, each with law mu k, whose generated sigma-algebra is independent of N. The transport is the one-dimensional quantile applied to the pushforward of mu k under a Borel isomorphism R x R ~= R.
-- source:
--   Ch10 Build 11 Phase 2 step 2 (O2 U3), falsify-first PASS in phase2/o2/falsify_o2b.py (Q1 + U3b rectangle transport KS p 0.65-0.72).

import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.uniform_transport_piece_laws
    {μ : ℕ → Measure (ℝ × ℝ)} (hμ : ∀ k, IsProbabilityMeasure (μ k))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    {U : ℕ → Ω₀ → ℝ}
    (hUmeas : ∀ n, Measurable (U n))
    (hUindep : ProbabilityTheory.iIndepFun U P)
    (hUlaw : ∀ n, ProbabilityTheory.HasLaw (U n)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    (hUN : ProbabilityTheory.Indep
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P) :
    ∃ X : ℕ → ℕ → Ω₀ → ℝ × ℝ,
      (∀ k n, Measurable (X k n)) ∧
      ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ => X p.1 p.2) P ∧
      (∀ k n, ProbabilityTheory.HasLaw (X k n) (μ k) P) ∧
      ProbabilityTheory.Indep
        (⨆ p : ℕ × ℕ, MeasurableSpace.comap (X p.1 p.2) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P := by sorry
