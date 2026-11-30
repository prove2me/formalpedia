-- Prove2me | Theorems.hex_00.hex_a4.Thm_Nikodym_Scaffold_card_image_base_of_subset
-- name    : Nikodym.Scaffold.card_image_base_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:59.141178+00:00
-- url     : https://prove2.me/theorems/00a4f5bf-0880-5af4-8f66-5c70057e7ad6
-- title:
--   Scaffold: card image base of subset
-- statement:
--   Blueprint C02: `|b(B)| = |B|` for every `B ⊆ digitSpace` when `2 ρ √n < 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L404-L407
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L404-L407

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}

theorem Nikodym.Scaffold.card_image_base_of_subset [DecidableEq R] (S : Scaffold b σ φ K₀ K₁)
    (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) (hq : 1 ≤ q) {B : Finset (Fin k → R)}
    (hB : B ⊆ digitSpace S n q k ρ) : (B.image (base n q k)).card = B.card := by sorry
