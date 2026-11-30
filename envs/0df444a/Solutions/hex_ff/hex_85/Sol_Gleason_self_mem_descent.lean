-- Prove2me | solution 1 for Gleason.self_mem_descent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:04.773746+00:00
-- url     : https://prove2.me/submissions/9e464bf3-c4b0-4204-b9c2-15792e32ebfb

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_d2.hex_d7.Thm_Gleason_inner_coldest_self

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution {p s : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) :
    s ∈ descent p s :=
  ⟨hs, inner_coldest_self p hs.1⟩
end Gleason
