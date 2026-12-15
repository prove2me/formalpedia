-- Prove2me | solution 1 for LangtonsAnt.HighwayCert.pos_stretchN_high
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:18.263825+00:00
-- url     : https://prove2.me/submissions/822a3558-d7a2-4619-a3d2-456696a47b1e

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_c6.hex_b3.Thm_LangtonsAnt_HighwayCert_pos_eq
import Theorems.hex_dd.hex_f3.Thm_LangtonsAnt_HighwayCert_shift
import Theorems.hex_5d.hex_a6.Thm_LangtonsAnt_agree_stretchN_high
import Theorems.hex_f3.hex_34.Thm_LangtonsAnt_run_shift

open LangtonsAnt in
theorem solution {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) (s : Int) (n : Nat) (hside : ∀ z, R z → s ≤ L.lev z) :
    ∀ j, (run j (stretchN L s n τ)).pos = (run j τ).pos + Cell.nsmul n L.u := by
  intro j
  rw [(c.shift (Cell.nsmul n L.u)).pos_eq hQ (agree_stretchN_high n (c.path 0 hQ) hside) j, run_shift]
  rfl
