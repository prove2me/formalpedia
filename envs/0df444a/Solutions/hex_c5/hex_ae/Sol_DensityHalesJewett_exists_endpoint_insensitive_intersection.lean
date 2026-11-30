-- Prove2me | solution 1 for DensityHalesJewett.exists_endpoint_insensitive_intersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:20.767358+00:00
-- url     : https://prove2.me/submissions/5c760d63-3732-414e-95a3-a56f8c08e3cd

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_61.hex_b9.Thm_DensityHalesJewett_endpointFamily_isInsensitive
public import Theorems.hex_33.hex_d1.Thm_DensityHalesJewett_endpointFamily_intersection_dense
public import Theorems.hex_42.hex_21.Thm_DensityHalesJewett_pullback_inter_endpointFamily_subset_restricted
public import Theorems.hex_5c.hex_da.Thm_DensityHalesJewett_restrictedParameterWords_density_le_eta
public import Theorems.hex_09.hex_b2.Thm_P2M_DensityHalesJewett_Parameters___le___div_six_21b0ff8b6ec6


set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k m n : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_large : insensitiveIntersectionDimension k δ ≤ m)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hfree : IsLineFree A)
    (hlines : Parameters.θ k δ / 2 ≤
      ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    ∃ C : Fin k → Finset (Fin m → Fin (k + 1)),
      (∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) ∧
      Parameters.θ k δ / 4 ≤ ((IsInsensitive.intersection C).dens : ℝ) ∧
      ((pullback V A ∩ IsInsensitive.intersection C).dens : ℝ) ≤
        Parameters.η k δ := by
  refine ⟨endpointFamily A V, endpointFamily_isInsensitive A V, ?_, ?_⟩
  · refine endpointFamily_intersection_dense hk hδ₀ A V ?_ hlines
    apply (restrictedParameterWords_density_le_eta hk hδ₀ hm_large).trans
    exact (Parameters.η_le_δ_div_six k δ).trans (by linarith)
  · refine le_trans ?_ <|
      restrictedParameterWords_density_le_eta hk hδ₀ hm_large
    exact_mod_cast Finset.dens_mono <|
      pullback_inter_endpointFamily_subset_restricted A V hfree
end DensityHalesJewett
