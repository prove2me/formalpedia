-- Prove2me | solution 1 for GraphBlocks.witness_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:18:27.869622+00:00
-- url     : https://prove2.me/submissions/a4a992f6-0fb6-4917-971b-147284c28277

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff
public import Theorems.hex_9f.hex_f8.Thm_GraphBlocks_IsNonseparable_sconn
public import Theorems.hex_45.hex_b4.Thm_GraphBlocks_exists_block_aux
public import Theorems.hex_4f.hex_33.Thm_GraphBlocks_eq_of_subset_cycle
public import Theorems.hex_99.hex_8b.Thm_ErdosRubinTaylor_connected_iff_sconn
public import Theorems.hex_ed.hex_f5.Thm_ErdosRubinTaylor_sconn_of_two_conn
public import Theorems.hex_07.hex_9f.Thm_ErdosRubinTaylor_three_le_of_not_clique


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
variable (G)
namespace GraphBlocks
theorem _root_.solution [Finite V] :
    (∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n)) ↔
      ∃ B : Set V, IsBlock G B ∧ ¬ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce B ≃g cycleGraph n) := by
  constructor
  · rintro ⟨S, h3, h2, hK, hC⟩
    have h2' : ∀ x ∈ S, SConn G (S \ {x}) := fun x hx => connected_iff_sconn.1 (h2 x hx)
    have hS : IsNonseparable G S :=
      isNonseparable_iff.2 ⟨sconn_of_two_conn h3 h2', fun x hx _ => h2' x hx⟩
    obtain ⟨B, hB, hSB⟩ := exists_block_aux hS
    refine ⟨B, hB, fun hK' => hK fun x hx y hy => hK' x (hSB hx) y (hSB hy),
      fun n hn => ⟨fun e => ?_⟩⟩
    have hSeq := eq_of_subset_cycle hS h3 hSB hB.1.sconn hn e
    rw [← hSeq] at e
    exact (hC n hn).false e
  · rintro ⟨B, hB, hK, hC⟩
    have h3 : 3 ≤ B.ncard := three_le_of_not_clique hB.1.sconn hK
    exact ⟨B, h3, fun x hx => hB.1.2 x hx h3, hK, hC⟩
end GraphBlocks
