-- Prove2me | solution 1 for LangtonsAnt.stackedChk_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:28.822644+00:00
-- url     : https://prove2.me/submissions/53cbe1a3-69da-46bf-96e8-76bf6e8e1e16

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
import Theorems.hex_08.hex_67.Thm_LangtonsAnt_transpChk_sound

open LangtonsAnt in
theorem solution (ν : Nat → Nat) : ∀ {cs : List Spec}, stackedChk cs = true → Stacked (layers ν cs)
| [], _ => trivial
  | a :: cs, h => by
    unfold stackedChk at h
    rw [Bool.and_eq_true] at h
    exact ⟨all_layers ν (fun _ hc => transpChk_sound ν hc) h.1, solution ν h.2⟩
