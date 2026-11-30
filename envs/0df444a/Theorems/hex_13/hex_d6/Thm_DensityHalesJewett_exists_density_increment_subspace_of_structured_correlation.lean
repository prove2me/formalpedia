-- Prove2me | Theorems.hex_13.hex_d6.Thm_DensityHalesJewett_exists_density_increment_subspace_of_structured_correlation
-- name    : DensityHalesJewett.exists_density_increment_subspace_of_structured_correlation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:59:20.043136+00:00
-- url     : https://prove2.me/theorems/13d6be03-c0b6-5559-b026-8119a7e27bc3
-- title:
--   Density Hales Jewett: exists density increment subspace of structured correlation
-- statement:
--   Tile a structured insensitive intersection and extract a dense tile.
--
--   Apply `IsInsensitive.exists_disjoint_subspaces_iInter` with error
--   `γ² / (4k)`.  Pairwise disjointness turns the densities on the tile ranges into finite sums, and
--   the uncovered-density estimate preserves half of the correlation gain.  Finite averaging then
--   selects one `d`-tile of relative `A`-density at least `δ + γ/2`; composing that tile with `V`
--   gives the required ambient subspace.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean#L285-L306
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean#L285-L306

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.exists_density_increment_subspace_of_structured_correlation {k d m n : ℕ}
    (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_tiling : IsInsensitive.intersectionTilingBound k k d
      (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (D : Fin k → Finset (Fin m → Fin (k + 1)))
    (hD : ∀ i, IsInsensitive i.castSucc (Fin.last k) (D i))
    (hDdense : Parameters.γ k δ ≤ ((IsInsensitive.intersection D).dens : ℝ))
    (hcorrelation : (δ + Parameters.γ k δ) *
        ((IsInsensitive.intersection D).dens : ℝ) ≤
      ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      δ + Parameters.γ k δ / 2 ≤ (Subspace.relativeDensity W A : ℝ) := by sorry
