-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_neg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:44:23.851277+00:00
-- url     : https://prove2.me/submissions/7803bce2-a1cb-43b8-91c3-d057d270eb72

import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false
open NumberField

theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (x : E) : IsCMField.complexConj E (-x) = -IsCMField.complexConj E x := by
  exact map_neg (IsCMField.complexConj E) x

#print axioms solution
