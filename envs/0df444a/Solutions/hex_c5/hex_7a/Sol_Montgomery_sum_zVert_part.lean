-- Prove2me | solution 1 for Montgomery.sum_zVert_part
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:13:51.51247+00:00
-- url     : https://prove2.me/submissions/6d736aa9-88d8-432a-b31b-b2624b375347

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_9a.hex_3c.Thm_Montgomery_card_filter_part_eq_one


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) (i : Fin r) :
    ∑ v ∈ P part i, zVert r G v = #(G.cliqueFinset r) := by
  unfold zVert
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun K hK => ?_
  rw [← card_filter, ← card_filter_part_eq_one hG hK i]
  congr 1
  ext x
  simp [P, and_comm]
end Montgomery
