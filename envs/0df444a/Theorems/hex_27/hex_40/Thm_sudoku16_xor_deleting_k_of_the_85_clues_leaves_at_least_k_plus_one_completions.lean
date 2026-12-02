-- Prove2me | Theorems.hex_27.hex_40.Thm_sudoku16_xor_deleting_k_of_the_85_clues_leaves_at_least_k_plus_one_completions
-- name    : sudoku16_xor_deleting_k_of_the_85_clues_leaves_at_least_k_plus_one_completions
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:31:22.347587+00:00
-- url     : https://prove2.me/theorems/2740f46a-0504-5ebf-aaab-3ecf4bd17ad4
-- title:
--   Erasing any k of the 85 clues in the XOR Sudoku leaves at least k + 1 distinct solutions
-- statement:
--   Choose any $k$ of the 85 clues in the [displayed 16 × 16 XOR Sudoku](https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e) and erase them. The remaining clues admit **at least $k+1$ distinct completed Sudoku boards**. For example, erasing any five clues gives at least six solutions. Each distinct board differs inside the 256 cells of the puzzle. The bound also applies when all 85 clues are erased.
--
--   The original board is one completion. For each erased clue take the alternative that changes it while preserving each of the other 84 original clues. Two alternatives associated with different erased clues disagree at the first one's clue. Keeping any subset of the original clues therefore gives the stated collection of distinct solutions. The result uses the [accepted one-clue witnesses](https://prove2.me/theorems/8d898590-2de0-527f-97ae-204ee57f77cb) and applies independently of the global minimum-clue computation.
-- source:
--   Corollary of the 85 explicit alternative Sudoku boards at https://prove2.me/theorems/8d898590-2de0-527f-97ae-204ee57f77cb

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

theorem sudoku16_xor_deleting_k_of_the_85_clues_leaves_at_least_k_plus_one_completions :
    let clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
    let place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
    let grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
    ∀ removed : Finset Nat, removed ⊆ clues.toFinset →
      ∃ boards : Fin (removed.card + 1) → Nat → Nat,
        Function.Injective (fun i (p : Fin 256) => boards i p.val) ∧
        ∀ i, (∀ p < 256, boards i p < 16) ∧
          (∀ h < 48, ((List.range 16).map (fun j => boards i (place h j))).Nodup) ∧
          ∀ q ∈ clues, q ∉ removed → boards i q = grid q := by sorry
