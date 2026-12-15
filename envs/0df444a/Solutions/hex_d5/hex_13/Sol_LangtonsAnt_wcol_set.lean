-- Prove2me | solution 1 for LangtonsAnt.wcol_set
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:34.157168+00:00
-- url     : https://prove2.me/submissions/d4a2b7e7-8279-4145-b2b7-dbad2f129c28

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_f0.hex_f7.Thm_LangtonsAnt_widx_inj

open LangtonsAnt in
theorem solution (o : Cell) (g : ByteArray) (p : Cell) (i : Nat) (hi : widx o p = some i) (h : i < g.size)
    (v : UInt8) (z : Cell) : wcol o (g.set i v h) z = if z = p then (v != 0) else wcol o g z := by
  unfold wcol
  cases hz : widx o z with
  | none =>
    have hne : z ≠ p := fun e => by rw [e, hi] at hz; cases hz
    rw [if_neg hne]
  | some j =>
    dsimp only
    by_cases hj : j < g.size
    · have hj' : j < (g.set i v h).size := by rw [ba_size_set]; exact hj
      rw [dif_pos hj', dif_pos hj, ba_get_set]
      by_cases e : i = j
      · rw [if_pos e, if_pos ((widx_inj hz hi).mp e)]
      · rw [if_neg e, if_neg (fun e' => e ((widx_inj hz hi).mpr e'))]
    · have hj' : ¬ j < (g.set i v h).size := by rw [ba_size_set]; exact hj
      have hne : z ≠ p := fun e => by
        rw [e, hi] at hz
        have := Option.some.inj hz
        omega
      rw [dif_neg hj', dif_neg hj, if_neg hne]
