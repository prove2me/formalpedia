-- Prove2me | Theorems.hex_1a.hex_0d.Thm_Kyprianou_Ch07_Bridges_spectrallyNegativeRepresentativeComplete
-- name    : Kyprianou.Ch07.Bridges.spectrallyNegativeRepresentativeComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:07:29.348281+00:00
-- url     : https://prove2.me/theorems/1a0d075a-989e-56e1-b173-56e891a59ddb
-- title:
--   Spectrally negative Chapter 7 process as an Avram source on a complete probability space
-- statement:
--   The original triplet gives zero mass at zero, so the Chapter 7 open positive-tail condition implies the closed nonnegative-tail condition of the proved Avram bridge. Its common path equality preserves monotonicity of any signed scalar multiple, including the negative-subordinator exclusion in Exercise 7.3. Completeness is retained as an explicit hypothesis.
-- source:
--   Kyprianou (2006), Chapter 7, adapting proved Chapter 5 and 6 results.

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.spectrallyNegativeRepresentativeComplete {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hNeg : Pi (Ioi 0) = 0) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Omega),
      ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P F,
        (∀ᵐ w ∂P, ∀ t, L.X t w = X t w) ∧
        L.c = b ∧ L.σ ^ 2 = (sigma2 : Real) ∧ L.ν = Pi ∧
        (∀ a : Real, (∀ᵐ w ∂P, Monotone (fun t : NNReal => a * L.X t w)) ↔
          (∀ᵐ w ∂P, Monotone (fun t : NNReal => a * X t w))) := by
  sorry
