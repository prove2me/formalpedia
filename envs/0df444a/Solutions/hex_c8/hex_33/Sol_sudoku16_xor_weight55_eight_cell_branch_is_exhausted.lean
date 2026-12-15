-- Prove2me | solution 1 for sudoku16_xor_weight55_eight_cell_branch_is_exhausted
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:55:14.900678+00:00
-- url     : https://prove2.me/submissions/0380c369-8597-4759-9b43-b3220fa3f95d

import Definitions.hex_a7.hex_9b.Def_sudoku16_xor_weight55_eight_cell_certificate
import Theorems.hex_56.hex_9b.Thm_sudoku16_xor_weight55_eight_panels_force_exterior_layout
import Theorems.hex_4d.hex_a6.Thm_sudoku16_xor_weight55_eight_cell_certificate_20528_23528
import Theorems.hex_34.hex_62.Thm_sudoku16_xor_weight55_eight_cell_certificate_23528_26528
import Theorems.hex_e2.hex_b9.Thm_sudoku16_xor_weight55_eight_cell_certificate_26528_29528
import Theorems.hex_bf.hex_2a.Thm_sudoku16_xor_weight55_eight_cell_certificate_29528_32383

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
set_option exponentiation.threshold 2048
open Weight55Exterior Weight55Switch
open Weight55Switch.RUP

private theorem negative : ∀ l : Fin 512, cut.testBit l.val = true →
    ∃ q : Fin 8, l.val = 2 * seed q.val + 1 := by decide +kernel
private theorem cutBound : cut < 2^512 := by decide +kernel
private theorem noCut {a : Nat → Bool} (h : Anchored a) : ¬ FastRUP.Sat a cut := by
  rintro ⟨l,bit,lit⟩
  have bound : l < 512 := by
    by_contra! ge
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    have off := Nat.testBit_lt_two_pow (lt_of_lt_of_le cutBound p)
    simp [off] at bit
  obtain ⟨q,eq⟩ := negative ⟨l,bound⟩ bit
  change l = 2 * seed q.val + 1 at eq
  have odd : l%2 ≠ 0 := by omega
  have half : l/2 = seed q.val := by omega
  simp [FastRUP.holds, odd, half, h q] at lit

private theorem retain {a : Nat → Bool} {m : Nat} (ok : FastRUP.Sat a m) (nc : ¬ FastRUP.Sat a cut) :
    FastRUP.Sat a (m ^^^ (m &&& cut)) := by
  obtain ⟨l,bit,lit⟩ := ok
  have off : cut.testBit l = false := by
    cases h : cut.testBit l
    · rfl
    · exact False.elim (nc ⟨l,h,lit⟩)
  exact ⟨l,by simp [Nat.testBit_xor,Nat.testBit_and,bit,off],lit⟩
private theorem listOK : ∀ q : Fin 48, ∃ i j : Fin 3, ∃ s : Fin (choices i j),
    entry i j s = (⟨catalogueIndex q.val % 397, Nat.mod_lt _ (by decide)⟩ : Fin 397) := by decide +kernel
theorem solution : ∀ a : Nat → Bool, Weight55Exterior.Model a → Weight55Switch.Anchored a → ∃ i j : Fin 3, ∃ s : Fin (Weight55Switch.choices i j), Weight55Exterior.Agrees a (Weight55Switch.entry i j s) := by
  intro a model anc
  by_contra missing
  have satBlock (k : Nat) : FastRUP.Sat a (blocker k) := by
    by_contra bad
    obtain ⟨i,j,s,h⟩ := listOK ⟨k%48,Nat.mod_lt _ (by decide)⟩
    change entry i j s = tag k at h
    apply missing
    refine ⟨i,j,s,?_⟩
    rw [h]
    exact sudoku16_xor_weight55_eight_panels_force_exterior_layout a (tag k) model bad
  have init : ∀ j < 20528, FastRUP.Sat a (db j) := by
    intro j hj
    rw [db,if_pos hj]
    apply retain _ (noCut anc)
    unfold raw
    split
    next h =>
      dsimp only
      split
      next v => exact model j h v
      next => exact satBlock 0
    next => exact satBlock _
  have allrows := sudoku16_xor_weight55_eight_cell_certificate_29528_32383 a (sudoku16_xor_weight55_eight_cell_certificate_26528_29528 a (sudoku16_xor_weight55_eight_cell_certificate_23528_26528 a (sudoku16_xor_weight55_eight_cell_certificate_20528_23528 a init)))
  obtain ⟨l,bit,_⟩ := allrows 32382 (by decide)
  have last : db 32382 = 0 := by decide +kernel
  simp [last] at bit
