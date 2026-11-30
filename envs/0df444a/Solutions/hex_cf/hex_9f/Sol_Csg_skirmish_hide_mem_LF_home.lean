-- Prove2me | solution 1 for Csg.skirmish_hide_mem_LF_home
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:44:37.990805+00:00
-- url     : https://prove2.me/submissions/39a254a5-f82f-4eb4-8b8f-8e29d169d558

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_f4.hex_87.Thm_Csg_skirmish_safe_le_LFOuter_safe

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    SkirmishPos.hide ∈ skirmishCSG.LF ({SkirmishPos.home} : Set SkirmishPos) :=
  (skirmishCSG.LFOuter ({SkirmishPos.home} : Set SkirmishPos)).le_gfp
    skirmish_safe_le_LFOuter_safe (by decide)
end Csg
