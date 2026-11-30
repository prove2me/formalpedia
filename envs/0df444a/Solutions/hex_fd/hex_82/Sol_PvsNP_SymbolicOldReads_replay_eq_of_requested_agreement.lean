-- Prove2me | solution 1 for PvsNP.SymbolicOldReads.replay_eq_of_requested_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T03:11:08.464803+00:00
-- url     : https://prove2.me/submissions/dc165539-9d76-47df-8076-02abd2aaa0a8

import Definitions.hex_cf.hex_1c.Def_SymbolicOldWorkReplay

set_option autoImplicit false

open PvsNP.SymbolicOldReads

namespace PvsNP.SymbolicOldReads

variable {Symbol State : Type}

theorem requested_subset [Inhabited Symbol] (machine : Transition Symbol State)
    (initial : ℤ → Symbol) (record : Replay Symbol State) :
    record.requested ⊆ (symbolic machine initial record).requested := by
  classical
  by_cases blind : ∀ a b, (machine record.state (record.maps record.head a)).1 =
      (machine record.state (record.maps record.head b)).1
  · simp only [symbolic, if_pos blind]
    exact Finset.Subset.refl _
  · simp only [symbolic, if_neg blind]
    exact Finset.subset_insert record.head record.requested

theorem symbolic_eq_of_requested_agreement [Inhabited Symbol]
    (machine : Transition Symbol State) (initial other : ℤ → Symbol)
    (record : Replay Symbol State)
    (same : ∀ p ∈ (symbolic machine initial record).requested, initial p = other p) :
    symbolic machine initial record = symbolic machine other record := by
  classical
  by_cases blind : ∀ a b, (machine record.state (record.maps record.head a)).1 =
      (machine record.state (record.maps record.head b)).1
  · simp only [symbolic, if_pos blind]
  · have present : record.head ∈ (symbolic machine initial record).requested := by
      simp only [symbolic, if_neg blind, Finset.mem_insert, true_or]
    simp only [symbolic, if_neg blind, same record.head present]

end PvsNP.SymbolicOldReads

theorem solution {Symbol State : Type} [Inhabited Symbol]
    (machine : Transition Symbol State) (initial other : ℤ → Symbol)
    (record : Replay Symbol State) (steps : ℕ)
    (same : ∀ p ∈ ((symbolic machine initial)^[steps] record).requested,
      initial p = other p) :
    (symbolic machine initial)^[steps] record = (symbolic machine other)^[steps] record := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    simp only [Function.iterate_succ_apply'] at same ⊢
    let prior := (symbolic machine initial)^[steps] record
    have previous : prior = (symbolic machine other)^[steps] record :=
      ih (fun p present => same p (requested_subset machine initial prior present))
    rw [← previous]
    exact symbolic_eq_of_requested_agreement machine initial other prior same

#print axioms solution
