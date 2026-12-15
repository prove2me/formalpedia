-- Prove2me | solution 1 for LangtonsAnt.abs_cstep
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:53.78901+00:00
-- url     : https://prove2.me/submissions/48a2b579-0b25-4c5f-9af5-4f8d76353041

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

open LangtonsAnt in
theorem solution (c : CSt) : (cstep c).abs = step c.abs := by
  unfold cstep
  by_cases h : c.black.contains c.pos = true
  · rw [if_pos h]
    apply State.ext
    · funext z
      show (c.black.erase c.pos).contains z = if z = c.pos then !c.black.contains z else c.black.contains z
      rw [Std.HashSet.contains_erase]
      by_cases e : z = c.pos
      · subst e; simp [h]
      · have e' : (c.pos == z) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h' => e h'.symm
        simp [e, e']
    · show c.pos + c.dir.left.vec = c.pos + (turn c.abs).vec
      have : turn c.abs = c.dir.left := by
        show (if c.black.contains c.pos then c.dir.left else c.dir.right) = c.dir.left
        rw [if_pos h]
      rw [this]
    · show c.dir.left = turn c.abs
      show c.dir.left = (if c.black.contains c.pos then c.dir.left else c.dir.right)
      rw [if_pos h]
  · rw [if_neg h]
    apply State.ext
    · funext z
      show (c.black.insert c.pos).contains z = if z = c.pos then !c.black.contains z else c.black.contains z
      rw [Std.HashSet.contains_insert]
      by_cases e : z = c.pos
      · subst e; simp [h]
      · have e' : (c.pos == z) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h' => e h'.symm
        simp [e, e']
    · show c.pos + c.dir.right.vec = c.pos + (turn c.abs).vec
      have : turn c.abs = c.dir.right := by
        show (if c.black.contains c.pos then c.dir.left else c.dir.right) = c.dir.right
        rw [if_neg h]
      rw [this]
    · show c.dir.right = (if c.black.contains c.pos then c.dir.left else c.dir.right)
      rw [if_neg h]
