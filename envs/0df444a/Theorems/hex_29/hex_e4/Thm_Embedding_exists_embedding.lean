-- Prove2me | Theorems.hex_29.hex_e4.Thm_Embedding_exists_embedding
-- name    : Embedding.exists_embedding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:19:01.338534+00:00
-- url     : https://prove2.me/theorems/29e4bf2d-136b-4f9c-a509-675084cee32d
-- title:
--   Embedding: exists embedding
-- statement:
--   **Embedding lemma, robust-density form.** Let `L` be a graph on a finite type `β` with
--   `k = card β` vertices and a proper colouring `c : β → Fin r`. Suppose that for all colours
--   `i ≠ j`, all subsets `A ⊆ s i`, `B ⊆ s j` with `#A ≥ η #(s i)` and `#B ≥ η #(s j)` have edge
--   density at least `d`, where `0 < η ≤ 1`, `0 < d ≤ 1`, `2 k η ≤ d ^ k`, and every part has at least
--   `2 k / d ^ k` vertices. Then there is an injective map `f : β → α` sending each `x` into `s (c x)`
--   and edges of `L` to edges of `G`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Embedding.lean#L38-L182
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Embedding.lean#L38-L182

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Embedding
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem Embedding.exists_embedding {β : Type*} [Fintype β] (L : SimpleGraph β) {r : ℕ}
    (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y) (s : Fin r → Finset α) {η d : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hηd : 2 * card β * η ≤ d ^ card β) (hsize : ∀ i, 2 * card β ≤ d ^ card β * #(s i))
    (hs : ∀ i j, i ≠ j → ∀ A ⊆ s i, ∀ B ⊆ s j, η * #(s i) ≤ #A → η * #(s j) ≤ #B →
      d ≤ G.edgeDensity A B) :
    ∃ f : β → α, Function.Injective f ∧ (∀ x, f x ∈ s (c x)) ∧
      ∀ x y, L.Adj x y → G.Adj (f x) (f y) := by sorry
