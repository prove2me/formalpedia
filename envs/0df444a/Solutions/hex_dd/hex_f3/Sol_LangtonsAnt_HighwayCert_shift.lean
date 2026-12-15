-- Prove2me | solution 1 for LangtonsAnt.HighwayCert.shift
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:55.310706+00:00
-- url     : https://prove2.me/submissions/e176a079-4e9b-496c-90cc-3c8fa4f63e9f

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_f3.hex_34.Thm_LangtonsAnt_run_shift

open LangtonsAnt in
theorem solution {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State} (c : HighwayCert Q w R τ) (a : Cell) :
    HighwayCert Q w (fun z => R (z - a)) (shift a τ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    show R (z + w - a)
    have e : z + w - a = z - a + w := by apply Cell.ext <;> simp <;> omega
    rw [e]
    exact c.closed _ hz
  · intro j hj
    rw [run_shift]
    show R ((run j τ).pos + a - a)
    rw [Cell.add_sub_cancel]
    exact c.path j hj
  · rw [run_shift]; exact c.dir
  · rw [run_shift]
    show (run Q τ).pos + a = τ.pos + a + w
    rw [c.pos]
    exact Cell.add_right_comm _ _ _
  · intro z hz
    rw [run_shift]
    show (run Q τ).col (z + w - a) = τ.col (z - a)
    have e : z + w - a = z - a + w := by apply Cell.ext <;> simp <;> omega
    rw [e]
    exact c.col _ hz
