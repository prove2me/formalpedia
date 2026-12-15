-- Prove2me | solution 1 for sudoku16_xor_weight55_projection_outside_eight_cell_branch
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:30:17.744072+00:00
-- url     : https://prove2.me/submissions/cc9eefef-eabd-4dfa-8979-6390651f2786
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_06.hex_5b.Def_sudoku16_xor_weight55_minimum_residual_pair_presentation
import Theorems.hex_e3.hex_ba.Thm_sudoku16_xor_weight55_residual_pair_presentation_number
import Theorems.hex_0e.hex_a4.Thm_sudoku16_xor_weight55_optimal_pair_support_for_exterior_models
import Theorems.hex_66.hex_92.Thm_sudoku16_xor_weight55_exterior_catalogue_realized

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option Elab.async false
open ExteriorPairJoin Weight55Exterior Weight55Switch
private theorem read_bit (n : Nat) (f : Nat → Bool) (j : Nat) (h : j < n) :
    (ExteriorPairJoin.read f n).testBit j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero .. 
    | succ j =>
      exact (Nat.testBit_bit_succ ..).trans (ih (fun q => f (q+1)) j (by omega))
private theorem onKey : ∀ l : Fin 512, ExteriorKeys.keyMask.testBit l.val = true →
    ∃ p : Fin 14, ∃ j : Fin 16, Weight55Panels.index (panel p) j.val = l.val/2 := by decide +kernel
private theorem matching (a : Nat → Bool) (t : Fin 397) (hw : ∀ p, words a p = exteriorRow t p) :
    ExteriorKeys.Matches a t := by
  obtain ⟨b,_,ag,hb⟩ := sudoku16_xor_weight55_exterior_catalogue_realized t
  rintro ⟨l,hbit,hl⟩
  obtain ⟨original,key⟩ := Bool.and_eq_true_iff.mp ((Nat.testBit_and ..).symm ▸ hbit)
  have lt : l < 512 := by
    by_contra! hi
    have bound : ExteriorKeys.keyMask < 2^512 := by decide +kernel
    have off := Nat.testBit_lt_two_pow (lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0<2) hi))
    simp [off] at key
  obtain ⟨p,j,hj⟩ := onKey ⟨l,lt⟩ key
  have eq := congrArg (fun w : Nat => w.testBit j.val) (hw p)
  simp only [exteriorRow,words,read_bit 16 _ j.val j.isLt] at eq
  change Weight55Panels.index (panel p) j.val = l/2 at hj
  rw [hj] at eq
  have same : b (l/2) = a (l/2) := (hb ⟨l/2,by omega⟩).trans eq.symm
  exact ag ⟨l,original,by simpa only [FastRUP.holds,same] using hl⟩
theorem solution : ∀ a : Nat → Bool, Weight55Exterior.Model a → ¬ Weight55Switch.Anchored a → ∃ t : Fin 397, ¬ Weight55Switch.Anchored (Weight55Exterior.layout t) ∧ ExteriorKeys.Matches a t := by
  intro a model outside
  obtain ⟨t,ht,hw⟩ := (sudoku16_xor_weight55_residual_pair_presentation_number.2.1 (words a)).1 (sudoku16_xor_weight55_optimal_pair_support_for_exterior_models a model outside)
  exact ⟨t,ht,matching a t hw⟩
