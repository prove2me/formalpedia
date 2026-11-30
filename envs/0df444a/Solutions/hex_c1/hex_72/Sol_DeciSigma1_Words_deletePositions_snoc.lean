-- Prove2me | solution 1 for DeciSigma1.Words.deletePositions_snoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:45:18.184148+00:00
-- url     : https://prove2.me/submissions/48988a91-9056-4502-8ea3-2da0773954f1

module
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Order.Interval.Finset.Nat
public import Definitions.hex_02.hex_05.Def_LeanPool_DeciSigma1_Words_Deletion
public import Theorems.hex_a4.hex_0c.Thm_DeciSigma1_Words_retainedCount_zero
public import Theorems.hex_e5.hex_38.Thm_DeciSigma1_Words_retainedCount_empty
public import Theorems.hex_d0.hex_26.Thm_DeciSigma1_Words_deletePositions_append
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc


attribute [local simp] DeciSigma1.Words.retainedCount_zero
attribute [local simp] DeciSigma1.Words.retainedCount_empty

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Words
open DeciSigma1.Readers
variable {α S : Type} {k : ℕ}
variable {D : Finset ℕ}
namespace DeciSigma1.Words
theorem _root_.solution (w : List α) (c : α) :
    deletePositions (w ++ [c]) D = deletePositions w D ++ if w.length ∈ D then [] else [c] := by
  rw [deletePositions_append]
  congr 1
  simp only [List.zipIdx_singleton]
  split_ifs with h <;> simp [h]
end DeciSigma1.Words
