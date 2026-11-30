-- Prove2me | Theorems.hex_1b.hex_ae.Thm_Nikodym_Scaffold_base_sub_base_eq
-- name    : Nikodym.Scaffold.base_sub_base_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:25.476667+00:00
-- url     : https://prove2.me/theorems/1baefa6e-078e-56fc-a77d-e15f5551f9e4
-- title:
--   Scaffold: base sub base eq
-- statement:
--   Blueprint T01c: if `w` and `w'` agree above `i`, then `b(w') - b(w) = yᵢ(w') - yᵢ(w)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L380-L387
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L380-L387

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.base_sub_base_eq (w w' : Fin k → R) (i : Fin k) (h : ∀ j, i < j → w' j = w j) :
    base n q k w' - base n q k w = prefixSum n q k w' i - prefixSum n q k w i := by sorry
