-- Prove2me | solution 1 for TuranStability.CliqueCounting.card_cliqueFinset_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:51:01.544349+00:00
-- url     : https://prove2.me/submissions/fd712166-964d-4951-ad8f-412049aa5999

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Theorems.hex_61.hex_3e.Thm_TuranStability_CliqueCounting_card_transversalCliques_ge_of_isUniform

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace CliqueCounting
theorem _root_.solution [Fintype α] [DecidableEq α] {r : ℕ} (s : Fin r → Finset α)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤ #(G.cliqueFinset r) := by
  refine (card_transversalCliques_ge_of_isUniform G s hε hd hεd hu hdens).trans ?_
  have key : ∀ x ∈ Fintype.piFinset s, ∀ i j, x i = x j → i = j := by
    intro x hx i j hij
    by_contra h
    rw [Fintype.mem_piFinset] at hx
    exact disjoint_left.1 (hdisj i j h) (hx i) (hij ▸ hx j)
  exact_mod_cast card_le_card_of_injOn (fun x => univ.image x) (by
    intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx
    obtain ⟨hx, hadj⟩ := hx
    simp only [coe_cliqueFinset]
    refine (isNClique_iff G).2 ⟨?_, ?_⟩
    · rw [isClique_iff, coe_image]
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hne
      exact hadj i j fun h => hne (by rw [h])
    · rw [card_image_of_injective _ fun i j h => key x hx i j h, card_univ, Fintype.card_fin]) (by
    intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx hy
    funext i
    have : x i ∈ univ.image y := by
      simp only at hxy; rw [← hxy]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨j, -, hj⟩ := mem_image.1 this
    obtain rfl : j = i := by
      by_contra h
      exact disjoint_left.1 (hdisj j i h) (hy.1 j) (hj ▸ hx.1 i)
    exact hj.symm)
end CliqueCounting
