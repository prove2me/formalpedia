-- Prove2me | Theorems.hex_12.hex_18.Thm_LateralTheory_E_ShiftLvlPf_ShiftLvl_of
-- name    : LateralTheory.E.ShiftLvlPf.ShiftLvl_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:04.20568+00:00
-- url     : https://prove2.me/theorems/1218c33b-2ede-58e5-9fbb-38cc74b5196c
-- title:
--   Shift Lvl Pf: Shift Lvl of
-- statement:
--   The Shift Lvl Pf construction uses the Shift Lvl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ShiftLvlPf.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ShiftLvlPf.lean#L67-L74

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_7c.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_ShiftLvlPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.ShiftLvlPf
universe u v

theorem LateralTheory.E.ShiftLvlPf.ShiftLvl_of : LateralTheory.E.CechFiltPf.ShiftLvl := by sorry
