-- Prove2me | solution 1 for Gleason.equator_subset_northern
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:22:28.460822+00:00
-- url     : https://prove2.me/submissions/58b5901a-2306-4126-94a7-5e92e9f2fedd

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution (p : EuclideanSpace ℝ (Fin 3)) : equator p ⊆ northern p :=
  fun _ h => ⟨h.1, h.2.ge⟩
end Gleason
