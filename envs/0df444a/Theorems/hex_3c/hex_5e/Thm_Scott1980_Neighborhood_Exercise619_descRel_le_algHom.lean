-- Prove2me | Theorems.hex_3c.hex_5e.Thm_Scott1980_Neighborhood_Exercise619_descRel_le_algHom
-- name    : Scott1980.Neighborhood.Exercise619.descRel_le_algHom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:42.066971+00:00
-- url     : https://prove2.me/theorems/3c5ebdb9-0508-5e76-8807-8d0237ed6832
-- title:
--   Exercise619: desc Rel le alg Hom
-- statement:
--   **`descAlgHom` is the least homomorphism**: `val ≤ g` for every homomorphism `g : Exp → D`. The
--   Kleene iterates `valₙ` lie below any fixed point `g` (induction: `val₀ = ⊥ ≤ g`, and the operator is
--   monotone with `g` its own fixed point), so their union `val` does too. This is the easy half of
--   initiality; the matching `g ≤ val` (so `g = val`) is the projection-chain argument of Phase 4.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L504-L509
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L504-L509

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {N : ScottSys} (hN : ([] : Str) ∈ N.sys.master) (B : TAlgebra (TexpF N))

theorem Scott1980.Neighborhood.Exercise619.descRel_le_algHom (g : AlgHom (ExpAlg N hN) B) : ∀ n, descRel hN B n ≤ g.hom.1
  := by sorry
