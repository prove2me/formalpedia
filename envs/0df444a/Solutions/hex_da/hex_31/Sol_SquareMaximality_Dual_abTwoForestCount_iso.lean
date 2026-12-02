-- Prove2me | solution 1 for SquareMaximality.Dual.abTwoForestCount_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:26:08.511166+00:00
-- url     : https://prove2.me/submissions/4426b687-70d1-457a-8ed2-b934206cb797

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a b : V) :
    abTwoForestCount G a b = abTwoForestCount H (e a) (e b) := by
  rw [abTwoForestCount, abTwoForestCount,
    Nat.card_congr (abTwoForestEquivOfIso e a b)]
end SquareMaximality.Dual
