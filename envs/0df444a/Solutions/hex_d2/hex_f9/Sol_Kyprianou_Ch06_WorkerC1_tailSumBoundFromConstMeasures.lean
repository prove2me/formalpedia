-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.tailSumBoundFromConstMeasures
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:14:48.049888+00:00
-- url     : https://prove2.me/submissions/fcc98861-1367-49e2-bdae-d135d19fc645

import Mathlib
set_option autoImplicit false
theorem solution (a b cn cm p : Real)
    (ha : a ≤ cn * p) (hb : b ≤ cm * p) :
    a + b ≤ (cn + cm) * p := by
  have h : (cn + cm) * p = cn * p + cm * p := by ring
  linarith
