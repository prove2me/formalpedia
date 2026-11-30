-- Prove2me | solution 1 for Kyprianou.Ch05.densityInitialMassNegligible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:21:41.736092+00:00
-- url     : https://prove2.me/submissions/22ab4a36-681d-4bc6-b85f-c0cc0b1a9a7c

import Mathlib.Topology.Instances.Real.Lemmas
open Filter
set_option autoImplicit false

/-- Fixed mass is negligible relative to a diverging normaliser. -/
theorem solution (u : Real → Real) (K : Real)
    (h : Tendsto (fun x : Real => x*u x) atTop atTop) :
    Tendsto (fun x : Real => K/(x*u x)) atTop (nhds 0) := by
  exact h.const_div_atTop K
