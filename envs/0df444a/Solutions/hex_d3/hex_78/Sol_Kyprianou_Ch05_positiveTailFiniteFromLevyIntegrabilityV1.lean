-- Prove2me | solution 1 for Kyprianou.Ch05.positiveTailFiniteFromLevyIntegrabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:04:12.634177+00:00
-- url     : https://prove2.me/submissions/54a5bc0b-d658-4663-a16d-0ab15459ba59

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Positive tails of a Levy measure are finite. -/
theorem solution (Pi : Measure Real)
    (h : (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤)
    (r : Real) (hr : 0 < r) : Pi (Ioi r) < ⊤ := by
  have hc : 0 < min (1 : Real) r := lt_min zero_lt_one hr
  have hb : ENNReal.ofReal (min 1 r) * Pi (Ioi r) < ⊤ := calc
    _ = ∫⁻ _ in Ioi r, ENNReal.ofReal (min 1 r) ∂Pi := by rw [setLIntegral_const]
    _ ≤ ∫⁻ z in Ioi r, ENNReal.ofReal (min 1 z) ∂Pi := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro z hz
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl hz.le)
    _ ≤ ∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi :=
      lintegral_mono' (Measure.restrict_mono_set _ (Ioi_subset_Ioi hr.le)) le_rfl
    _ < ⊤ := h
  by_contra! hf
  rw [top_unique hf, ENNReal.mul_top (by positivity : ENNReal.ofReal (min 1 r) ≠ 0)] at hb
  exact lt_irrefl _ hb
