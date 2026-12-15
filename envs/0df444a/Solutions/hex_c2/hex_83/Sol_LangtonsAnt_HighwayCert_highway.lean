-- Prove2me | solution 1 for LangtonsAnt.HighwayCert.highway
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:21.462857+00:00
-- url     : https://prove2.me/submissions/eb0efdc7-535a-4033-b7c3-3dc1f50ec2ed

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_33.hex_15.Thm_LangtonsAnt_highway_lemma

open LangtonsAnt in
theorem solution {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State} (c : HighwayCert Q w R τ) (hQ : 0 < Q) :
    ∀ n, (run (n + Q) τ).pos = (run n τ).pos + w :=
  highway_lemma τ Q w R hQ c.closed c.path c.dir c.pos c.col
