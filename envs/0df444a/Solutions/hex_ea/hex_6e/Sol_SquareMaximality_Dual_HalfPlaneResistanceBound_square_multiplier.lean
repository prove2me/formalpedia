-- Prove2me | solution 1 for SquareMaximality.Dual.HalfPlaneResistanceBound.square_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:12:10.796464+00:00
-- url     : https://prove2.me/submissions/5e4dd014-f41d-43d0-81d4-f3c29687b7d7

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
namespace HalfPlaneResistanceBound
theorem _root_.solution
    { κ : ℝ} (h : HalfPlaneResistanceBound κ)
    {V : Type} [Fintype V]
    (G : SimpleGraph V) (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    Real.exp κ ≤ wordsPrefixMultiplier G coord k := by
  have hr := h G coord k hk z hLattice hsquare hcoord
  rw [wordsPrefixResistance] at hr
  linarith
end HalfPlaneResistanceBound
end SquareMaximality.Dual
