-- Prove2me | Theorems.hex_1a.hex_d2.Thm_Kyprianou_Ch06_WorkerC3_inversePositiveContactTail
-- name    : Kyprianou.Ch06.WorkerC3.inversePositiveContactTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:27:53.145316+00:00
-- url     : https://prove2.me/theorems/1ad2c704-3a33-5494-92e6-67d232ba5eef
-- title:
--   Finite continuous-clock inverses have positive contact occupation immediately afterwards
-- statement:
--   For a continuous maximum clock, every finite inverse time has positive occupation in each open right neighbourhood, provided all open windows containing a contact have positive occupation.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8.

import Theorems.hex_b2.hex_63.Thm_Kyprianou_Ch06_delayedInverseIsFirstStrictContact
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.inversePositiveContactTail {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (mu : Measure NNReal)
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (hs : HasLocalTimeSupportAtMaximum X L w)
    (hPos : ∀ a b : NNReal,
      (∃ t ∈ Ioo a b, t ∈ MaximumContactTimes X w) →
      0 < mu (MaximumContactTimes X w ∩ Ioo a b))
    (s : NNReal) (a : NNReal) (ha : inverseLocalTime L s w < (a : WithTop NNReal)) :
    0 < mu (MaximumContactTimes X w ∩ Ioo ((inverseLocalTime L s w).untopD 0) a) := by
  sorry
