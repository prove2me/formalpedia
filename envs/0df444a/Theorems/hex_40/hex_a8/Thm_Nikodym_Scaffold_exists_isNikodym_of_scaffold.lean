-- Prove2me | Theorems.hex_40.hex_a8.Thm_Nikodym_Scaffold_exists_isNikodym_of_scaffold
-- name    : Nikodym.Scaffold.exists_isNikodym_of_scaffold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:49:22.97942+00:00
-- url     : https://prove2.me/theorems/40a83812-bde9-55f2-976d-2b82c8545c78
-- title:
--   Scaffold: exists is Nikodym of scaffold
-- statement:
--   Blueprint E02 (fixed-scaffold theorem): under `Scaffold`, `K₀ > 0`, `Fintype.card ι = n ≥ 1`,
--   `k = h - 1 ≥ 1`, `Fintype.card F = q ≥ 2^(n 2^k)` and `10 ≤ M`, there is a Nikodym set
--   `N ⊆ F^(k+1)` with
--
--   `q^(k+1) - |N| ≥ E01const n k K₀ · q^((k+1) - 2⁻¹^k - 3(k+1)/n)`.
--
--   The set is `univ \ ptSet` for a trace fiber `A` (C01, `T = γ M`) and an energy fiber `B` (C02,
--   `ρ = rho n k`); `IsNikodym` is T01 + P01 and the count is T01 + E01.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L322-L344
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L322-L344

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ}

theorem Nikodym.Scaffold.exists_isNikodym_of_scaffold (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀)
    (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hqF : Fintype.card F = q)
    (hq : 2 ^ (n * 2 ^ k) ≤ q) (hM : 10 ≤ Params.M n q) :
    ∃ N : Finset (Fin (k + 1) → F), IsNikodym N ∧
      E01const n k K₀ * (q : ℝ) ^ ((k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n) ≤
        (Fintype.card F : ℝ) ^ (k + 1) - N.card := by sorry
