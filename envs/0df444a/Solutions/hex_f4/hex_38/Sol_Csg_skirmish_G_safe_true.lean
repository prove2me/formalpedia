-- Prove2me | solution 1 for Csg.skirmish_G_safe_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:44:00.854533+00:00
-- url     : https://prove2.me/submissions/a5bea8a9-f6f1-476d-b73f-5556a3952482

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_49.hex_f1.Thm_Csg_skirmishSafe_eq_G

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution : SkirmishPos.hide ∈ skirmishCSG.G skirmishSafe := by
  rw [skirmishSafe_eq_G]
  decide
end Csg
