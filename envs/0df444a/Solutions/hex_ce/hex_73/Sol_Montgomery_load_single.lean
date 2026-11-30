-- Prove2me | solution 1 for Montgomery.load_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:08:27.561803+00:00
-- url     : https://prove2.me/submissions/88a5f311-3f65-4c84-993d-fb0438f63eb1

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution (T : Finset V) (p q : V) :
    load r G (Pi.single T 1) p q =
      if T ∈ G.cliqueFinset r ∧ p ∈ T ∧ q ∈ T then 1 else 0 := by
  unfold load
  rw [sum_filter]
  by_cases hT : T ∈ G.cliqueFinset r
  · rw [sum_eq_single_of_mem T hT]
    · by_cases h : p ∈ T ∧ q ∈ T <;> simp [h, hT]
    · intro K _ hK
      simp [Pi.single_apply, hK]
  · rw [sum_eq_zero]
    · simp [hT]
    · intro K hK
      have : K ≠ T := fun h => hT (h ▸ hK)
      simp [Pi.single_apply, this]
end Montgomery
