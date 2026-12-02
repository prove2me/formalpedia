-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.position_fst_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:30:50.796573+00:00
-- url     : https://prove2.me/submissions/2dc63f7a-d2bf-454f-8a11-a5676f8b86f9

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n t : ℕ} (ω : Word n) :
    (position ω t).1 = ∑ j ∈ Finset.range t, (stepAt ω j).1 := by
  rw [position, Prod.fst_sum]
end SquareMaximality.ClosedWalk
