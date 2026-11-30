-- Prove2me | solution 1 for DensityHalesJewett.exists_dense_firstFailurePiece
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:50.770012+00:00
-- url     : https://prove2.me/submissions/c0829abb-c33a-4e0e-a541-e49c0376ff93

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_29.hex_3f.Thm_DensityHalesJewett_firstFailurePiece_density_sums
public import Theorems.hex_b1.hex_3b.Thm_DensityHalesJewett_exists_dense_firstFailurePiece_of_density_sums

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (C : Fin k → Finset X)
    (hweighted : (δ + 6 * Parameters.η k δ) *
        ((IsInsensitive.intersection C)ᶜ.dens : ℝ) ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ))
    (hlarge : δ - 3 * Parameters.η k δ ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ)) :
    ∃ i : Fin k,
      Parameters.γ k δ ≤ ((firstFailurePiece C i).dens : ℝ) ∧
      (δ + Parameters.γ k δ) * ((firstFailurePiece C i).dens : ℝ) ≤
        ((A ∩ firstFailurePiece C i).dens : ℝ) := by
  obtain ⟨hsumPieces, hsumIntersections⟩ :=
    firstFailurePiece_density_sums A C
  exact exists_dense_firstFailurePiece_of_density_sums hk hδ₀ hδ₁ A C hweighted
    hlarge hsumPieces hsumIntersections
end DensityHalesJewett
