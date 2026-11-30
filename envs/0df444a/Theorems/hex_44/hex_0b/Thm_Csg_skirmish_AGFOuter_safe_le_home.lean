-- Prove2me | Theorems.hex_44.hex_0b.Thm_Csg_skirmish_AGFOuter_safe_le_home
-- name    : Csg.skirmish_AGFOuter_safe_le_home
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T23:26:17.772848+00:00
-- url     : https://prove2.me/theorems/440b6bed-acd2-4da3-b3db-f351d0a3f1bc
-- title:
--   Csg: skirmish AGFOuter safe le home
-- statement:
--   The Csg construction uses the skirmish AGFOuter safe le home property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L1308-L1312
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L1308-L1312

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
set_option autoImplicit true
open Csg

theorem Csg.skirmish_AGFOuter_safe_le_home :
    skirmishCSG.AGFOuter ({SkirmishPos.home} : Set SkirmishPos) skirmishSafe
      ≤ ({SkirmishPos.home} : Set SkirmishPos) := by sorry
