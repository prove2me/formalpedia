-- Prove2me | solution 2 for Scott1980.Neighborhood.RatInterval.mem_filterAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:40.232016+00:00
-- url     : https://prove2.me/submissions/d4b5799c-933b-43df-93ad-5d0016453712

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
  exact Iff.rfl
