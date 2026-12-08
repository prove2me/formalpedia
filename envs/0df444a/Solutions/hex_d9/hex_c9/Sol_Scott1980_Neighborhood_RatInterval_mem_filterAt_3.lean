-- Prove2me | solution 3 for Scott1980.Neighborhood.RatInterval.mem_filterAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:11.862521+00:00
-- url     : https://prove2.me/submissions/58e2d179-a7e2-4a1e-b16b-2dc8f012a21d

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import Definitions.hex_38.hex_ff.Def_Scott1980_Neighborhood_Exercise117
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.RatInterval
open NeighborhoodSystem
theorem solution {t : ℝ} {X : Set ℝ} :
    (filterAt t).mem X ↔ ratIntervalMem X ∧ t ∈ X := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold filterAt; try unfold mem; try unfold ratIntervalMem; first | tauto | simp_all | grind | aesop)
