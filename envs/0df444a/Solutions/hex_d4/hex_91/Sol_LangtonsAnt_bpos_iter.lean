-- Prove2me | solution 1 for LangtonsAnt.bpos_iter
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:25.607835+00:00
-- url     : https://prove2.me/submissions/4f354058-deaa-4918-9104-53a992ff401e

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_ca.hex_80.Thm_LangtonsAnt_certChk_sound
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

/-
Two black cells: the covering argument (`proofs/langtons_ant/two_black_cells.md`, Section 6), in Lean.

The file defines three checks and proves that they imply the theorem:

* `blankCheck` : the blank grid is on its highway from the block 101 on;
* `checkNear t toks` for `t < 104 · 141` : the cell on which the ant of the blank grid stands at
  the time `t`, if this is its first visit, is treated as a *near* first cell (`nearCore`);
* `checkFar j toks` for `j < 104` : the cell of the time `104 · 141 + j`, if the ant has not been
  on it since the block 101, is the base cell of a *far* family (`farCore`), whose members are
  the cells that the ant visits first at the times `104 · 141 + j + 104 n`.

`toks` is a list of integers with the guards of the families. It is not trusted: the theorem
`two_black_cells_origin` holds whenever, for every `t` and every `j`, *some* list makes the check
return `true`.
-/

namespace LangtonsAnt

/-! ### Far first cells -/

/-! ### The blank grid -/

theorem check0_period {cells : List Cell} {w : Drift} {final : Nat} (h : check0 cells w final = true) :
    ∀ j, (run (P * final + j + P) (ofCells cells)).pos
      = (run (P * final + j) (ofCells cells)).pos + w.vec := by
  have hb := mkBlock_ok (crunFast (P * final) (initC cells))
  rw [abs_crunFast, initC_abs] at hb
  have hcert := certChk_sound hb h
  intro j
  have key := hcert.highway P_pos j
  rw [← run_add, ← run_add, ← Nat.add_assoc] at key
  exact key

/-- The blank grid: the motion is periodic from the block 101 on. -/
theorem bpos_period (hB : blankCheck = true) (j : Nat) :
    bpos (P * 101 + j + P) = bpos (P * 101 + j) + Drift.mm.vec :=
  check0_period hB j

/-! ### The theorem -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (hB : blankCheck = true) :
    ∀ (m j : Nat), bpos (P * 101 + j + P * m) = bpos (P * 101 + j) + Cell.nsmul m Drift.mm.vec
| 0, j => by
    rw [Nat.mul_zero, Nat.add_zero, Cell.add_nsmul_zero]
  | m + 1, j => by
    have e : P * 101 + j + P * (m + 1) = P * 101 + (j + P * m) + P := by rw [Nat.mul_succ P m]; omega
    have e' : P * 101 + (j + P * m) = P * 101 + j + P * m := by omega
    rw [e, bpos_period hB (j + P * m), e', solution hB m j]
    apply Cell.ext <;> simp [Cell.nsmul] <;> rw [Int.add_mul] <;> omega
