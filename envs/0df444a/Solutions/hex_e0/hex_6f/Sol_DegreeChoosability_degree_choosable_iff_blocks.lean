-- Prove2me | solution 1 for DegreeChoosability.degree_choosable_iff_blocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:39:22.733423+00:00
-- url     : https://prove2.me/submissions/3679e786-587a-41c4-bd74-e3673fd05400

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_a0.hex_4d.Thm_GraphBlocks_degree_choosable_iff_blocks


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open DegreeChoosability
open GraphBlocks
variable {V : Type*} [Fintype V]
namespace DegreeChoosability
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    (∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) →
        ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) ↔
      ∃ B : Set V, IsBlock G B ∧ ¬ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce B ≃g cycleGraph n) :=
  GraphBlocks.degree_choosable_iff_blocks G hconn
end DegreeChoosability
