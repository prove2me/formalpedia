-- Prove2me | solution 2 for QEC.Coding.FiberBundle.TwistGraph.outNeighbor_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:27:34.317145+00:00
-- url     : https://prove2.me/submissions/5ee26980-d3f1-4327-b91d-dad78ae3776c

import Mathlib
import Definitions.hex_60.hex_1e.Def_QEC_Coding_FiberBundle_RandomTwist
import Definitions.hex_6e.hex_cf.Def_QEC_Coding_FiberBundle_TwistGraph
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.TwistGraph
open scoped BigOperators
theorem solution
    {r typeCount ell : Nat}
    [NeZero ell]
    (sample : RandomTwist.Sample r typeCount ell)
    (τ : Fin typeCount) (u : ZMod ell) :
    outNeighbor sample τ u = u + step sample τ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold outNeighbor; try unfold sample; try unfold step; first | rfl | omega | ring | norm_num | simp_all | grind)
