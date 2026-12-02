-- Prove2me | solution 1 for SquareMaximality.Dual.spanningForestCount_eq_treeCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:19:13.482459+00:00
-- url     : https://prove2.me/submissions/1e3f47e6-6e1c-4627-8de1-3936e2fcd924

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    spanningForestCount G = treeCount G := by
  rw [spanningForestCount, treeCount,
    Nat.card_congr (spanningForestEquivTree hG)]
end SquareMaximality.Dual
