-- Prove2me | solution 1 for Csg.skirmish_safe_le_LFGX_safe_safe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:27:29.417797+00:00
-- url     : https://prove2.me/submissions/b5572a8e-1b6f-4dd4-9059-559ef762adb5

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_f6.hex_45.Thm_OrderHom_map_map_bot_le_lfp
import Theorems.hex_c3.hex_eb.Thm_Csg_skirmish_safe_le_LFGY_safe_safe_empty
import Theorems.hex_c7.hex_57.Thm_Csg_skirmish_safe_le_LFGY_safe_safe_safe

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    skirmishSafe ≤ skirmishCSG.LFGX skirmishSafe skirmishSafe := by
  have hmono : skirmishCSG.LFGY skirmishSafe skirmishSafe skirmishSafe ≤
      skirmishCSG.LFGY skirmishSafe skirmishSafe
        (skirmishCSG.LFGY skirmishSafe skirmishSafe (∅ : Set SkirmishPos)) :=
    skirmishCSG.LFGY_mono_x skirmishSafe skirmishSafe skirmish_safe_le_LFGY_safe_safe_empty
  have hchain : skirmishSafe ≤
      skirmishCSG.LFGY skirmishSafe skirmishSafe
        (skirmishCSG.LFGY skirmishSafe skirmishSafe (∅ : Set SkirmishPos)) :=
    skirmish_safe_le_LFGY_safe_safe_safe.trans hmono
  have hbot : skirmishCSG.LFGMiddle skirmishSafe skirmishSafe (⊥ : Set SkirmishPos)
      = skirmishCSG.LFGY skirmishSafe skirmishSafe (∅ : Set SkirmishPos) := by
    change skirmishCSG.LFGY skirmishSafe skirmishSafe (⊥ : Set SkirmishPos)
      = skirmishCSG.LFGY skirmishSafe skirmishSafe (∅ : Set SkirmishPos)
    rw [Set.bot_eq_empty]
  have hffbot : skirmishSafe ≤
      skirmishCSG.LFGMiddle skirmishSafe skirmishSafe
        (skirmishCSG.LFGMiddle skirmishSafe skirmishSafe ⊥) := by
    change skirmishSafe ≤ skirmishCSG.LFGY skirmishSafe skirmishSafe
        (skirmishCSG.LFGMiddle skirmishSafe skirmishSafe ⊥)
    rw [hbot]
    exact hchain
  exact hffbot.trans (OrderHom.map_map_bot_le_lfp
    (skirmishCSG.LFGMiddle skirmishSafe skirmishSafe))
end Csg
