-- Prove2me | solution 1 for DensityHalesJewett.not_exists_sparse_correlated_fibers_certificate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:21.347851+00:00
-- url     : https://prove2.me/submissions/feb748ab-bca6-4102-b6a1-d2a0c5f0219d

module
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Mathlib.Tactic.Linarith
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Theorems.hex_93.hex_37.Thm_DensityHalesJewett_exists_popular_line_of_dense_suffixes

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1))) :
    ¬ ∃ M : ℕ, Parameters.m₀ k δ ≤ M ∧
      ∃ W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι,
        (∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) ∧
        ∀ l : Combinatorics.Line (Fin k) (Fin M),
          ((Finset.univ.filter fun y ↦
            ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) <
              Parameters.θ k δ := by
  rintro ⟨M, hM, W, hfibers, hsparse⟩
  obtain ⟨l, hl⟩ :=
    exists_popular_line_of_dense_suffixes hk hDHJ hδ₀ hδ₁ hM A W hfibers
  exact (not_lt_of_ge hl) (hsparse l)
end DensityHalesJewett
