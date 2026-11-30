-- Prove2me | Theorems.hex_0e.hex_2c.Thm_LateralTheory_KummerTheory_LHCut_affNbhd
-- name    : LateralTheory.KummerTheory.LHCut.affNbhd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:26:42.84265+00:00
-- url     : https://prove2.me/theorems/0e2cb364-a626-5fa2-9bb7-3c5d0bfcb86d
-- title:
--   LHCut: aff Nbhd
-- statement:
--   The LHCut construction uses the aff Nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocCokPf.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocCokPf.lean#L20-L24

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

theorem LateralTheory.KummerTheory.LHCut.affNbhd : AffNbhd := by sorry
