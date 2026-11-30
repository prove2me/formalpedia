-- Prove2me | Theorems.hex_21.hex_14.Thm_DensityHalesJewett_exists_finite_structured_tiling
-- name    : DensityHalesJewett.exists_finite_structured_tiling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:58:20.575381+00:00
-- url     : https://prove2.me/theorems/21140b7f-f395-5246-8b1f-10e799c1d696
-- title:
--   Density Hales Jewett: exists finite structured tiling
-- statement:
--   The insensitive-intersection tiling theorem supplies a nonempty finite family of disjoint
--   `d`-subspaces with small uncovered part.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean#L75-L124
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean#L75-L124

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

theorem DensityHalesJewett.exists_finite_structured_tiling {k d m : ℕ}
    (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_tiling : IsInsensitive.intersectionTilingBound k k d
      (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m)
    (D : Fin k → Finset (Fin m → Fin (k + 1)))
    (hD : ∀ i, IsInsensitive i.castSucc (Fin.last k) (D i))
    (hDdense : Parameters.γ k δ ≤ ((IsInsensitive.intersection D).dens : ℝ)) :
    ∃ 𝒱 : Finset (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m)),
      𝒱.Nonempty ∧
      (∀ W ∈ 𝒱, Subspace.IsContained W (IsInsensitive.intersection D)) ∧
      ((𝒱 : Set (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m))).PairwiseDisjoint fun W ↦
        (Subspace.range W : Set (Fin m → Fin (k + 1)))) ∧
      ((IsInsensitive.uncovered (η := Fin d)
        (IsInsensitive.intersection D) (𝒱 : Set _)).dens : ℝ) <
        Parameters.γ k δ ^ 2 / 2 := by sorry
