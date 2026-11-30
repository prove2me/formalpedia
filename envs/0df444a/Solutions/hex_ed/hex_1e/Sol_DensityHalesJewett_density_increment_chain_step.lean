-- Prove2me | solution 1 for DensityHalesJewett.density_increment_chain_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:02.372596+00:00
-- url     : https://prove2.me/submissions/426e8c90-3f42-4bb6-899d-b5c4b75e029d

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_ad.hex_ec.Thm_DensityHalesJewett_Subspace_relativeDensity_compose
public import Theorems.hex_cd.hex_6a.Thm_DensityHalesJewett_density_increment
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_77.hex_ed.Thm_P2M_DensityHalesJewett_Parameters___mono_lowerBound_1fc0855c2a91
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k R n j : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ → ℕ) (hd : ∀ t, t ≤ R → 1 ≤ d t)
    (hstep : ∀ t, t < R →
      incrementBound k (d (t + 1))
        (δ + (t : ℝ) * (Parameters.γ k δ / 2)) ≤ d t)
    (hj : j < R) (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n))
    (hV : δ + (j : ℝ) * (Parameters.γ k δ / 2) ≤
      (Subspace.relativeDensity V A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ W : Combinatorics.Subspace (Fin (d (j + 1))) (Fin (k + 1)) (Fin n),
        δ + ((j + 1 : ℕ) : ℝ) * (Parameters.γ k δ / 2) ≤
          (Subspace.relativeDensity W A : ℝ) := by
  let : Nontrivial (Fin (k + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      simp only [Fintype.card_fin]
      omega)
  let ρ := δ + (j : ℝ) * (Parameters.γ k δ / 2)
  have hγ := Parameters.γ_mono_lowerBound hk hδ
  have hρ₀ : 0 < ρ := by
    dsimp only [ρ]
    nlinarith [hγ.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
  have hρ₁ : ρ ≤ 1 := hV.trans (by exact_mod_cast Finset.dens_le_one (s := pullback V A))
  have hinc := density_increment hk hDHJ (d (j + 1))
    (hd (j + 1) (Nat.succ_le_of_lt hj)) ρ hρ₀ hρ₁ (d j) (hstep j hj)
      (pullback V A) (by
        simpa only [ρ, Subspace.relativeDensity, pullback] using hV)
  obtain ⟨l, hl⟩ | ⟨U, hU⟩ := hinc
  · left
    use Subspace.mapLine V l
    intro a
    simpa only [Subspace.mapLine_apply, pullback, Finset.mem_filter, Finset.mem_univ,
      true_and] using hl a
  · right
    use Subspace.compose V U
    rw [Subspace.relativeDensity_compose]
    dsimp only [ρ] at hU
    have hδρ : δ ≤ δ + (j : ℝ) * (Parameters.γ k δ / 2) := by
      nlinarith [hγ.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
    norm_num [Nat.cast_add, Nat.cast_one]
    linarith [hγ.2 _ hδρ]
end DensityHalesJewett
