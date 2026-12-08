-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_inv
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:44:44.193054+00:00
-- url     : https://prove2.me/submissions/0cdefe81-ec9a-435f-8d46-f46f0d640dd6

import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false
open NumberField

theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (x : E) : IsCMField.complexConj E x⁻¹ = (IsCMField.complexConj E x)⁻¹ := by
  exact map_inv₀ (IsCMField.complexConj E) x

#print axioms solution
