-- Prove2me | solution 3 for Scott1980.Neighborhood.Lindenbaum.toSet_injective
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:22:17.40668+00:00
-- url     : https://prove2.me/submissions/2aca7f53-214b-42e2-bf60-274cc1958275

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
theorem _root_.solution : Function.Injective Lindenbaum.toSet  := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h φ =>
    induction b using Quotient.inductionOn with
    | h ψ => exact Quotient.sound (semanticEquiv_iff_evalSet_eq.mpr h)

