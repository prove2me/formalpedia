-- Prove2me | solution 2 for Scott1980.Neighborhood.Lindenbaum.toSet_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:01.912184+00:00
-- url     : https://prove2.me/submissions/7097568b-c633-4e82-b1ec-966f00da2a25

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
namespace Lindenbaum
theorem _root_.solution : Function.Injective Lindenbaum.toSet := by
  intro x y
  induction x using Quotient.ind with
  | _ φ =>
    induction y using Quotient.ind with
    | _ ψ =>
      intro h
      exact Quotient.sound (semanticEquiv_iff_evalSet_eq.mpr h)
end Lindenbaum
end Scott1980.Neighborhood
