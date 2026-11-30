-- Prove2me | solution 1 for Scott1980.Neighborhood.RatInterval.mem_filterAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:00:42.41484+00:00
-- url     : https://prove2.me/submissions/9d9b9953-b8cc-4930-af7e-bb3357be7267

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
namespace Scott1980.Neighborhood.RatInterval
theorem _root_.solution {t : ℝ} {X : Set ℝ} :
    (filterAt t).mem X ↔ ratIntervalMem X ∧ t ∈ X := Iff.rfl
end Scott1980.Neighborhood.RatInterval
