-- Prove2me | Theorems.hex_01.hex_45.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockMeshLimitV3
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockMeshLimitV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T15:31:53.153883+00:00
-- url     : https://prove2.me/theorems/01450137-28a4-5f11-800c-2746817794ce
-- title:
--   Public right continuity of the inverse excursion clock from above
-- statement:
--   For almost every path with a continuous nondecreasing local-time clock starting at zero, inverse local-time levels along the reciprocal mesh decreasing to s converge to the inverse at s, including when that inverse is infinite.
-- source:
--   Derived inverse-clock continuity lemma used in the strict-tail contact approximation argument for Kyprianou (2006), Chapter 6, Theorem 6.15. Public, source-faithful successor to the owner-private V2 authoring record, required for import into the public regular-clock mission target.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_60.hex_4a.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockValueContinuousV2
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockMeshLimitV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (L : NNReal -> Omega -> NNReal)
    (hMono : ∀ᵐ w ∂P, Monotone (fun t : NNReal => L t w))
    (hContinuous : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w))
    (hZero : ∀ᵐ w ∂P, L 0 w = 0)
    (s : NNReal) :
    ∀ᵐ w ∂P, Tendsto
      (fun n : Nat => excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w)
      atTop (nhds (excursionInverseClockV2 L s w)) := by sorry
