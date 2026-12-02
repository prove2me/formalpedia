-- Prove2me | Theorems.hex_3a.hex_a4.Thm_sudoku16_xor_85_clues_force_one_board_and_k_erasures_give_k_plus_one_boards
-- name    : sudoku16_xor_85_clues_force_one_board_and_k_erasures_give_k_plus_one_boards
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T20:09:11.782341+00:00
-- url     : https://prove2.me/theorems/3aa4181c-fec5-55c0-83e6-ff4c88e1a7dd
-- title:
--   The 85-Key Sudoku Theorem
-- statement:
--   ### The 85-Key Sudoku Theorem
--
--   These 85 clues unlock a single solution to this 16 × 16 Sudoku. Remove any five and at least six solutions become possible.
--
--   **These 85 clues determine exactly one completed 16 × 16 Sudoku. Erasing any $k$ of them permits at least $k+1$ distinct completions.** In particular the 85 clues form a *critical set*: every proper subset admits multiple solutions. The statement covers every choice of deleted cells, including $k=0$ and $k=85$.
--
--   ```text
--   04...5....A....F
--   ..9....C.7.F2...
--   .6.E3.B.0...1...
--   3.....A.1..D.48.
--   ..C...D.6.E..3.B
--   5..9.0C.7.....E.
--   .2..7......8..D9
--   ..F..2.A.1..4...
--   8...9.15.E..B...
--   .D..8.....3...26
--   A....F....04.D..
--   ..37...69....C..
--   ...0D9.....2..7.
--   ...1..4..B..EA..
--   ..6....3C8....5.
--   FB..E.....5....0
--   ```
--
--   Symbols are hexadecimal 0–F and dots are blank cells. In the solution, row $(a,b)$ and column $(c,d)$ carry $(a\oplus d,b\oplus c)$, with the four coordinates numbered 0–3.
--
--   ### Why the conclusions hold
--
--   The original XOR board obeys every row, column and box constraint. [Uniqueness for all 85 clues](https://prove2.me/theorems/ab12edb3-3746-5184-8e5e-c6694d72879e) follows from a verified 14,986-step refutation of an alternative completion. For each of the 85 clues there is a second legal board which changes that clue and preserves the other 84. On erasing any $k$ clues, take the original board and the $k$ corresponding alternatives. Two alternatives differ at the clue singled out by either one of them. The proof checks that the boards are different inside the 256 cells. [Quantitative deletion theorem](https://prove2.me/theorems/2740f46a-0504-5ebf-aaab-3ecf4bd17ad4).
--
--   ### Immediate consequences
--
--   Erasing any one clue leaves at least two solutions, erasing any five leaves at least six, and erasing any ten leaves at least eleven. For a fixed $k$, the conclusion applies to all $\binom{85}{k}$ choices of erased clues. The separate [global minimum-clue result](https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e) concerns all choices of 84 cells anywhere on this grid.
--
--   Construction family: [Eppstein and Zhang, section 4](https://arxiv.org/html/2607.05728v1#S4).
-- source:
--   Synthesis of the explicit uniqueness and deletion certificates for https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup

theorem sudoku16_xor_85_clues_force_one_board_and_k_erasures_give_k_plus_one_boards :
    let clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
    let place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
    let grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
    clues.toFinset.card = 85 ∧
      (∀ g : Nat → Nat, (∀ p < 256, g p < 16) →
        (∀ h < 48, ((List.range 16).map (fun j => g (place h j))).Nodup) →
        (∀ q ∈ clues, g q = grid q) → ∀ p < 256, g p = grid p) ∧
    ∀ removed : Finset Nat, removed ⊆ clues.toFinset →
      ∃ boards : Fin (removed.card + 1) → Nat → Nat,
        Function.Injective (fun i (p : Fin 256) => boards i p.val) ∧
        ∀ i, (∀ p < 256, boards i p < 16) ∧
          (∀ h < 48, ((List.range 16).map (fun j => boards i (place h j))).Nodup) ∧
          ∀ q ∈ clues, q ∉ removed → boards i q = grid q := by sorry
