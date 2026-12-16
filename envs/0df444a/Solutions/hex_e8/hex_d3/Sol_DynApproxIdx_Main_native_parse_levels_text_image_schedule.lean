-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_text_image_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-16T15:11:15.338155+00:00
-- url     : https://prove2.me/submissions/a4ad0c6a-673c-47ca-8eab-11db6baa6ae4

import Definitions.hex_6d.hex_49.Def_DynApproxIdx_Main_NativeParseLevelsTextImageSchedule
import Theorems.hex_ee.hex_03.Thm_DynApproxIdx_Main_native_parse_levels_text_image_schedule_v2

set_option autoImplicit false

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextImageSchedule

/-- `NativeParseLevelsTextImageSchedule.Spec`, definitionally the Proved `_v2`. -/
theorem parseLevelsTextImageSchedule_proof :
    NativeParseLevelsTextImageSchedule.Spec :=
  native_parse_levels_text_image_schedule_v2

end DynApproxIdx.Main

/-- Top-level mirror for `/verify`. -/
theorem solution : DynApproxIdx.Main.NativeParseLevelsTextImageSchedule.Spec :=
  DynApproxIdx.Main.parseLevelsTextImageSchedule_proof
