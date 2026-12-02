-- Prove2me | solution 1 for SquareMaximality.paper_equality_iff_latticeSquare_of_penalties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:44.675385+00:00
-- url     : https://prove2.me/submissions/79f109a4-b7ef-44c4-ba80-6bce9f86351b

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Theorems.hex_b9.hex_2a.Thm_SquareMaximality_equality_iff_latticeSquare_of_inputs

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    (inputs : EqualityInputs squareLatticeEntropy)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n :=
  equality_iff_latticeSquare_of_inputs inputs hn S hcard
end SquareMaximality
