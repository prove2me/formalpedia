-- Prove2me | solution 1 for Sublemma.MO.mo_447507
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:22.618477+00:00
-- url     : https://prove2.me/submissions/8a9cf5ea-5c1e-4f64-94f0-d998520cd2da

import Mathlib

set_option autoImplicit false

theorem solution : ∀ u : ZMod 7, u ≠ 0 →
    (Finset.univ.filter (fun x : ZMod 7 => (1 - x) * (1 - x) = u * x)).card =
      if u = 3 then 1 else if u = 4 ∨ u = 6 then 2 else 0 := by
  decide
