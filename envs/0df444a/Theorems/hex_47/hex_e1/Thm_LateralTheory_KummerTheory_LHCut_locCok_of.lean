-- Prove2me | Theorems.hex_47.hex_e1.Thm_LateralTheory_KummerTheory_LHCut_locCok_of
-- name    : LateralTheory.KummerTheory.LHCut.locCok_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:43.224547+00:00
-- url     : https://prove2.me/theorems/47e1b87a-6e8d-5005-b11f-15f88d548c19
-- title:
--   LHCut: loc Cok of
-- statement:
--   The LHCut construction uses the loc Cok of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocCokPf.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocCokPf.lean#L26-L48

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_72.hex_8d.Def_Development_EtaleCohomology_KummerTheory_LocCokPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.locCok_of (hA : AffNbhd) (hC : CokAff) : LocCok := by sorry
