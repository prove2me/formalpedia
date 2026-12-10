-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.TwConj.countable_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T09:47:15.498023+00:00
-- url     : https://prove2.me/submissions/2ab96d84-28a5-4ea1-8c5f-59820023aa90

import Mathlib
set_option autoImplicit false
theorem solution {K : Type} [Field K] (e : K →+* ℂ) : {a : K | IsAlgebraic ℚ (e a)}.Countable := by
  have h : {x : ℂ | IsAlgebraic ℚ x}.Countable := by
    exact Algebraic.countable ℚ ℂ
  exact h.preimage_of_injOn (e.injective.injOn) |>.mono (fun a ha => ha)
