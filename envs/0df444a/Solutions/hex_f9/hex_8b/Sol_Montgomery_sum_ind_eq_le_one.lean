-- Prove2me | solution 1 for Montgomery.sum_ind_eq_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:33:38.968079+00:00
-- url     : https://prove2.me/submissions/b2a25786-bc63-4241-ac0f-00f311211961

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (ℋ : Finset (Finset V)) (S : Finset V) :
    ∑ A ∈ ℋ, ind (A = S) ≤ 1 := by
  unfold ind
  rw [sum_boole]
  have : #{A ∈ ℋ | A = S} ≤ 1 := by
    refine (card_le_card fun A hA => mem_singleton.2 (mem_filter.1 hA).2).trans ?_
    simp
  exact_mod_cast this
end Montgomery
