-- Prove2me | solution 1 for Csg.skirmish_hide_not_mem_SGF_home
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:44:46.53113+00:00
-- url     : https://prove2.me/submissions/9f59517e-13bb-465d-a18f-1de778cfcb70

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_8c.hex_0b.Thm_Csg_skirmish_SGF_home_le_home

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    SkirmishPos.hide ∉ skirmishCSG.SGF ({SkirmishPos.home} : Set SkirmishPos) := by
  intro hmem
  exact absurd (Set.eq_of_mem_singleton (skirmish_SGF_home_le_home hmem)) (by decide)
end Csg
