-- Prove2me | solution 1 for SymQStab.Nine.slabCover
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:24:19.868377+00:00
-- url     : https://prove2.me/submissions/33cd5183-40d0-4bbd-97ee-86022ec2a26d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_7f.hex_00.Thm_SymQStab_Nine_slab00
import Theorems.hex_d8.hex_a6.Thm_SymQStab_Nine_slab01
import Theorems.hex_32.hex_2c.Thm_SymQStab_Nine_slab02
import Theorems.hex_e9.hex_21.Thm_SymQStab_Nine_slab03
import Theorems.hex_28.hex_98.Thm_SymQStab_Nine_slab04
import Theorems.hex_e4.hex_ed.Thm_SymQStab_Nine_slab05
import Theorems.hex_b0.hex_aa.Thm_SymQStab_Nine_slab06
import Theorems.hex_3e.hex_1c.Thm_SymQStab_Nine_slab07
import Theorems.hex_ac.hex_88.Thm_SymQStab_Nine_slab08
import Theorems.hex_97.hex_a8.Thm_SymQStab_Nine_slab09
import Theorems.hex_e3.hex_b3.Thm_SymQStab_Nine_slab10
import Theorems.hex_c1.hex_89.Thm_SymQStab_Nine_slab11
import Theorems.hex_07.hex_71.Thm_SymQStab_Nine_slab12
import Theorems.hex_ed.hex_ee.Thm_SymQStab_Nine_slab13
import Theorems.hex_1a.hex_f4.Thm_SymQStab_Nine_slab14
import Theorems.hex_19.hex_d4.Thm_SymQStab_Nine_slab15
import Theorems.hex_53.hex_1d.Thm_SymQStab_Nine_slab16
import Theorems.hex_50.hex_b5.Thm_SymQStab_Nine_slab17
import Theorems.hex_53.hex_89.Thm_SymQStab_Nine_slab18
import Theorems.hex_c1.hex_b5.Thm_SymQStab_Nine_slab19
import Theorems.hex_05.hex_bd.Thm_SymQStab_Nine_slab20
import Theorems.hex_3d.hex_2d.Thm_SymQStab_Nine_slab21
import Theorems.hex_3f.hex_7b.Thm_SymQStab_Nine_slab22
import Theorems.hex_83.hex_17.Thm_SymQStab_Nine_slab23
import Theorems.hex_9b.hex_15.Thm_SymQStab_Nine_slab24
import Theorems.hex_06.hex_a1.Thm_SymQStab_Nine_slab25
import Theorems.hex_54.hex_65.Thm_SymQStab_Nine_slab26
import Theorems.hex_61.hex_73.Thm_SymQStab_Nine_slab27
import Theorems.hex_08.hex_b3.Thm_SymQStab_Nine_slab28
import Theorems.hex_5f.hex_3c.Thm_SymQStab_Nine_slab29
import Theorems.hex_90.hex_eb.Thm_SymQStab_Nine_slab30
import Theorems.hex_82.hex_d8.Thm_SymQStab_Nine_slab31
import Theorems.hex_61.hex_5e.Thm_SymQStab_Nine_slab32
import Theorems.hex_d0.hex_23.Thm_SymQStab_Nine_slab33
import Theorems.hex_42.hex_35.Thm_SymQStab_Nine_slab34
import Theorems.hex_d9.hex_7c.Thm_SymQStab_Nine_slab35
import Theorems.hex_4e.hex_f9.Thm_SymQStab_Nine_slab36

open SymQStab.Structure (MonotoneSlabStrict Q9Slabs SlabCover)

theorem solution :
    SlabCover := by
  intro p hp
  simp only [Q9Slabs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab00
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab01
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab02
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab03
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab04
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab05
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab06
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab07
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab08
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab09
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab10
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab11
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab12
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab13
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab14
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab15
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab16
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab17
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab18
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab19
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab20
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab21
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab22
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab23
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab24
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab25
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab26
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab27
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab28
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab29
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab30
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab31
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab32
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab33
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab34
  rcases hp with rfl | hp
  · exact SymQStab.Nine.slab35
  · subst hp; exact SymQStab.Nine.slab36
