-- Prove2me | solution 1 for DensityHalesJewett.density_increment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:26.966784+00:00
-- url     : https://prove2.me/submissions/5cea1b39-0a71-44b9-b7bd-cb9e863b66f4

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Theorems.hex_2b.hex_1d.Thm_DensityHalesJewett_incrementBound_spec
public import Theorems.hex_13.hex_d6.Thm_DensityHalesJewett_exists_density_increment_subspace_of_structured_correlation
public import Theorems.hex_20.hex_38.Thm_DensityHalesJewett_exists_structured_correlation


set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k)
    (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (n : ℕ) (hn : incrementBound k d δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
        δ + Parameters.γ k δ / 2 ≤ (Subspace.relativeDensity V A : ℝ) := by
  classical
  by_cases hfree : IsLineFree A
  · obtain ⟨m, hm, hm_large, hmn, hm_tiling⟩ :=
      incrementBound_spec hk hDHJ hd hδ₀ hδ₁ hn
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let : Nonempty (Combinatorics.Line (Fin k) (Fin m)) :=
      ⟨Combinatorics.Line.diagonal (Fin k) (Fin m)⟩
    obtain ⟨V, D, hD, hDdense, hcorrelation⟩ :=
      exists_structured_correlation hk hDHJ m n hm δ hδ₀ hδ₁ hm_large hmn A hA hfree
    exact Or.inr <|
      exists_density_increment_subspace_of_structured_correlation hk hDHJ hd hδ₀ hδ₁ hm_tiling
        A V D hD hDdense hcorrelation
  · rw [IsLineFree] at hfree
    push Not at hfree
    left
    exact hfree
end DensityHalesJewett
