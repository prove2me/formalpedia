-- Prove2me | Theorems.hex_29.hex_ac.Thm_Kyprianou_Ch06_WorkerA_negativeIncrementBoundImpliesFiniteJumpVariation
-- name    : Kyprianou.Ch06.WorkerA.negativeIncrementBoundImpliesFiniteJumpVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:53:34.256636+00:00
-- url     : https://prove2.me/theorems/29acfe9e-21ef-40b5-9ad5-f2f4a7275047
-- title:
--   A linear small-time negative first-moment bound implies finite truncated jump variation
-- statement:
--   Use a common small-time triplet sequence. Its signed truncated first moment is bounded, and the negative-part bound bounds the absolute truncated moment. Continuous tests vanishing near zero transfer this to the Levy measure.
-- source:
--   Kyprianou (2006), Theorem 6.5, alternative finite-grid proof of the unbounded-variation direction.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open ProbabilityTheory Topology Set

theorem Kyprianou.Ch06.WorkerA.negativeIncrementBoundImpliesFiniteJumpVariation
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBound : ∃ (C : Real) (δ : NNReal), 0 ≤ C ∧ 0 < δ ∧
      ∀ t : NNReal, 0 < t → t < δ →
        (∫ w, min 1 (max 0 (-X t w)) ∂P) ≤ C * (t : Real)) :
    (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ := by
  sorry
