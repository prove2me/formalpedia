-- Prove2me | Theorems.hex_28.hex_37.Thm_LateralTheory_KummerTheory_GluePf_Glue_of
-- name    : LateralTheory.KummerTheory.GluePf.Glue_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:26:24.906224+00:00
-- url     : https://prove2.me/theorems/2837b99b-5907-5ca6-9551-80836e76322d
-- title:
--   Glue Pf: Glue of
-- statement:
--   The Glue Pf construction uses the Glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GluePf.lean#L45-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GluePf.lean#L45-L74

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.GluePf

theorem LateralTheory.KummerTheory.GluePf.Glue_of : LateralTheory.KummerTheory.ContCut.Glue := by sorry
