-- Prove2me | solution 1 for TuranStability.CliqueRemoval.regularityReduced_edges_card_aux_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:05:51.097507+00:00
-- url     : https://prove2.me/submissions/e586dbfa-5f44-4a9e-ad3e-a8c90d4cfa3e

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Theorems.hex_26.hex_a9.Thm_TuranStability_CliqueRemoval_unreduced_edges_subset_prime

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}
namespace CliqueRemoval
theorem _root_.solution [Nonempty α] {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hηε : η ≤ ε / 8) (hP : P.IsEquipartition)
    (hPε : P.IsUniform G η) (hP' : 4 / ε ≤ #P.parts) :
    (#G.edgeFinset - #(G.regularityReduced P η (ε / 4)).edgeFinset : ℝ)
      < ε * (card α ^ 2 : ℕ) := by
  let A := (P.nonUniforms G η).biUnion fun (U, V) ↦ U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G (ε / 4)).biUnion fun (U, V) ↦ G.interedges U V
  suffices h : 2 * (#G.edgeFinset - #(G.regularityReduced P η (ε / 4)).edgeFinset : ℝ)
      < 2 * ε * (card α ^ 2 : ℕ) by linarith
  calc
    _ = (#((univ ×ˢ univ).filter fun (x, y) ↦
          G.Adj x y ∧ ¬(G.regularityReduced P η (ε / 4)).Adj x y) : ℝ) := by
      rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
      · norm_cast
        rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
      · gcongr with xy _
        exact fun hxy ↦ regularityReduced_le hxy
    _ ≤ (#(A ∪ B ∪ C) : ℝ) := by
      exact_mod_cast card_le_card (unreduced_edges_subset' (G := G) (P := P) (η := η) (δ := ε / 4))
    _ ≤ #(A ∪ B) + #C := mod_cast (card_union_le _ _)
    _ ≤ #A + #B + #C := by gcongr; exact mod_cast card_union_le _ _
    _ < 4 * η * card α ^ 2 + _ + _ := by
      gcongr; exact hP.sum_nonUniforms_lt univ_nonempty hη hPε
    _ ≤ 4 * (ε / 8) * card α ^ 2 + ε / 2 * card α ^ 2 + 4 * (ε / 4) * card α ^ 2 := by
      gcongr
      · exact hP.card_biUnion_offDiag_le hε hP'
      · exact hP.card_interedges_sparsePairs_le (G := G) (ε := ε / 4) (by positivity)
    _ = 2 * ε * (card α ^ 2 : ℕ) := by push_cast; ring
end CliqueRemoval
