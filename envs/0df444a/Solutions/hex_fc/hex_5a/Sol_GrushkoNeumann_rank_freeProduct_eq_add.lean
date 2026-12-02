-- Prove2me | solution 1 for GrushkoNeumann.rank_freeProduct_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:37:23.21415+00:00
-- url     : https://prove2.me/submissions/1c5e49e3-040e-48be-91e8-121905a1f777

import Definitions.hex_8b.hex_d5.Def_MarshallHall
import Definitions.hex_81.hex_0b.Def_GrushkoNeumann
import Theorems.hex_8c.hex_45.Thm_MarshallHall_rank_freeProduct_eq_add


set_option autoImplicit true
open Monoid.Coprod
universe u
open GrushkoNeumann
namespace GrushkoNeumann
theorem _root_.solution {G H : Type u} [Group G] [Group H]
    [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H :=
  MarshallHall.rank_freeProduct_eq_add
end GrushkoNeumann
