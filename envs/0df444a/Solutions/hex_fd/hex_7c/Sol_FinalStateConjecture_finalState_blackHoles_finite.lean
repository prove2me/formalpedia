-- Prove2me | solution 1 for FinalStateConjecture.finalState_blackHoles_finite
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:31:47.198584+00:00
-- url     : https://prove2.me/submissions/b3be071f-af75-4961-8fc4-514623173266

import Mathlib
import Definitions.hex_ab.hex_ff.Def_FinalState_Defs

open FinalStateConjecture

theorem solution (state : FinalState) :
    (state.blackHoles : Set KerrBlackHole).Finite := by
  exact state.blackHoles.finite_toSet

#print axioms solution
