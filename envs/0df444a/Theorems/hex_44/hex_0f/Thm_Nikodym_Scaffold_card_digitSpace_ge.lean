-- Prove2me | Theorems.hex_44.hex_0f.Thm_Nikodym_Scaffold_card_digitSpace_ge
-- name    : Nikodym.Scaffold.card_digitSpace_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:06.091977+00:00
-- url     : https://prove2.me/theorems/440fb781-cdc9-464a-b6f4-93f9a36ec990
-- title:
--   Scaffold: card digit Space ge
-- statement:
--   Blueprint E01: the size of the digit space,
--   `|W| ≥ (ρ / (2 n K₀))^(n k) q^(1 - 2⁻¹^k)` for `q ≥ 2^(n 2^k)` and `ρ ≥ 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L126-L158
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L126-L158

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.card_digitSpace_ge (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) (hρ : 0 ≤ ρ) :
    (ρ / (2 * n * K₀)) ^ (n * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k) ≤
      ((digitSpace S n q k ρ).card : ℝ) := by sorry
