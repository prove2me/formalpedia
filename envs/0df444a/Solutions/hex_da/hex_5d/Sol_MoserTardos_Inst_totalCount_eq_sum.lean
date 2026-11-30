-- Prove2me | solution 1 for MoserTardos.Inst.totalCount_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:35:20.970336+00:00
-- url     : https://prove2.me/submissions/83de434f-e054-49c9-9c33-737233a4189b

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
namespace MoserTardos.Inst
theorem _root_.solution (T : ι → ℕ → α) (t : ℕ) :
    I.totalCount T t = ∑ j, I.count T j t := by
  classical
  unfold totalCount count
  rw [← card_biUnion]
  · congr 1
    ext s
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨hs, j, hj⟩
      exact ⟨j, hs, hj⟩
    · rintro ⟨j, hs, hj⟩
      exact ⟨hs, j, hj⟩
  · intro j _ k _ hjk
    refine disjoint_left.2 fun s hs hs' => hjk ?_
    exact Option.some.inj ((mem_filter.1 hs).2.symm.trans (mem_filter.1 hs').2)
end MoserTardos.Inst
