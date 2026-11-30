-- Prove2me | solution 1 for Scott1980.Neighborhood.Lindenbaum.toSet_injective
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:18:56.976519+00:00
-- url     : https://prove2.me/submissions/848841b5-461a-4250-b630-236a82404f35

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem solution : Function.Injective Lindenbaum.toSet := by
  intro x y h
  refine Quotient.inductionOn₂ x y (fun _ _ h => ?_) h
  exact Quotient.sound (semanticEquiv_iff_evalSet_eq.mpr h)
