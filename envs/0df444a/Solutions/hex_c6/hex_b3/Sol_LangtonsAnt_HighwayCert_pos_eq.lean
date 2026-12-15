-- Prove2me | solution 1 for LangtonsAnt.HighwayCert.pos_eq
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:19.413831+00:00
-- url     : https://prove2.me/submissions/6b0931d9-3534-420d-a47d-35fd0381862a

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run
import Theorems.hex_69.hex_5f.Thm_LangtonsAnt_HighwayCert_agree
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway

open LangtonsAnt in
theorem solution {Q : Nat} {w : Cell} {R : Cell → Prop} {τ τ' : State} (c : HighwayCert Q w R τ)
    (hQ : 0 < Q) (h : Agree R τ τ') : ∀ n, (run n τ').pos = (run n τ).pos := by
  have copy : ∀ n, n ≤ Q → Agree R (run n τ) (run n τ') :=
    fun n hn => h.run n (fun j hj => c.path j (by omega))
  have h1 := c.highway hQ
  have h2 := (c.agree h).highway hQ
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn : n < Q
    · exact ((copy n (by omega)).pos).symm
    · have e : n = (n - Q) + Q := by omega
      rw [e, h1 (n - Q), h2 (n - Q), ih (n - Q) (by omega)]
