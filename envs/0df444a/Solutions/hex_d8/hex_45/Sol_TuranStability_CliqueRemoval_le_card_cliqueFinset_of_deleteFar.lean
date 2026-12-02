-- Prove2me | solution 1 for TuranStability.CliqueRemoval.le_card_cliqueFinset_of_deleteFar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:07:41.254206+00:00
-- url     : https://prove2.me/submissions/f826b426-ccfb-43b7-9129-68622a49855c

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Theorems.hex_f6.hex_6b.Thm_TuranStability_CliqueRemoval_regularityReduced_edges_card_aux_prime
public import Theorems.hex_f5.hex_7c.Thm_TuranStability_CliqueRemoval_card_cliqueFinset_ge_of_mem_reduced

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}
namespace CliqueRemoval
theorem _root_.solution (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun H ↦ H.CliqueFree r) (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ r ≤ #(G.cliqueFinset r) := by
  classical
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · refine ⟨1, one_pos, fun α _ _ G _ _ ↦ ?_⟩
    have : 0 < #(G.cliqueFinset 0) := card_pos.2 ⟨∅, by simp⟩
    simp only [pow_zero, mul_one, Nat.one_le_cast]
    exact this
  set d : ℝ := ε / 8 with hd_def
  have hd : 0 < d := by positivity
  set η : ℝ := min (ε / 8) (d ^ (r - 1) / (2 * r + 1)) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε / 8 := min_le_left _ _
  have hηd : 2 * r * η ≤ d ^ (r - 1) := by
    have h1 : η ≤ d ^ (r - 1) / (2 * r + 1) := min_le_right _ _
    have hp : 0 < d ^ (r - 1) := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hdη : d + η ≤ ε / 4 := by linarith
  set l : ℕ := ⌈4 / ε⌉₊ with hl_def
  have hl : 4 / ε ≤ l := Nat.le_ceil _
  set B : ℕ := SzemerediRegularity.bound η l with hB_def
  have hB : (0 : ℝ) < B := by positivity
  set δ : ℝ := min 1 (min (1 / (2 * (l + 1) ^ r)) (d ^ r.choose 2 / 2 ^ r * (1 / (2 * B)) ^ r))
    with hδ_def
  have hδ1 : δ ≤ 1 / (2 * (l + 1) ^ r) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ d ^ r.choose 2 / 2 ^ r * (1 / (2 * B)) ^ r :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, by positivity, fun α _ _ G _ hG ↦ ?_⟩
  have hδ0 : 0 ≤ δ := by positivity
  obtain hn | hn := Nat.eq_zero_or_pos (card α)
  · rw [hn, Nat.cast_zero, zero_pow hr.ne', mul_zero]
    positivity
  have hnc : ¬ G.CliqueFree r := by
    intro h
    have := hG (s := ∅) (empty_subset _) (by simpa only [coe_empty, deleteEdges_empty] using h)
    rw [Finset.card_empty, Nat.cast_zero] at this
    have : (0 : ℝ) < ε * (card α ^ 2 : ℕ) := by positivity
    linarith
  rcases le_total (card α) l with hl' | hl'
  · obtain ⟨t, ht⟩ : ∃ t, G.IsNClique r t := by
      simpa [CliqueFree] using hnc
    have h1 : (1 : ℝ) ≤ #(G.cliqueFinset r) := by
      exact_mod_cast card_pos.2 ⟨t, mem_cliqueFinset_iff.2 ht⟩
    calc δ * card α ^ r ≤ 1 / (2 * (l + 1) ^ r) * (l + 1) ^ r := by
          gcongr
          exact_mod_cast hl'.trans (Nat.le_succ l)
      _ = 1 / 2 := by field_simp
      _ ≤ _ := by linarith
  · have : Nonempty α := Fintype.card_pos_iff.1 hn
    obtain ⟨P, hP₁, hP₂, hP₃, hP₄⟩ := szemeredi_regularity G hη hl'
    have hP' : 4 / ε ≤ #P.parts := hl.trans (Nat.cast_le.2 hP₂)
    have k := regularityReduced_edges_card_aux' hε hη hηε hP₁ hP₄ hP'
    have hnc' : ¬ (G.regularityReduced P η (ε / 4)).CliqueFree r := by
      intro h
      have := (deleteFar_iff.1 hG) regularityReduced_le h
      linarith
    obtain ⟨t, ht⟩ : ∃ t, (G.regularityReduced P η (ε / 4)).IsNClique r t := by
      simpa [CliqueFree] using hnc'
    have := card_cliqueFinset_ge_of_mem_reduced hη hd hηd hdη hP₁ hP₃ ht
    calc δ * card α ^ r ≤ d ^ r.choose 2 / 2 ^ r * (1 / (2 * B)) ^ r * card α ^ r := by
          gcongr
      _ = d ^ r.choose 2 / 2 ^ r * (card α / (2 * B : ℝ)) ^ r := by
          rw [div_pow, div_pow, div_pow, one_pow]; ring
      _ ≤ _ := this
end CliqueRemoval
