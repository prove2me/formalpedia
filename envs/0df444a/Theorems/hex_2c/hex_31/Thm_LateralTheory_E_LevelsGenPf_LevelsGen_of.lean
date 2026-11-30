-- Prove2me | Theorems.hex_2c.hex_31.Thm_LateralTheory_E_LevelsGenPf_LevelsGen_of
-- name    : LateralTheory.E.LevelsGenPf.LevelsGen_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:25.345168+00:00
-- url     : https://prove2.me/theorems/2c31596d-e163-58e0-ba62-8f69461c4aae
-- title:
--   Levels Gen Pf: Levels Gen of
-- statement:
--   The Levels Gen Pf construction uses the Levels Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpectrumLimits.lean#L56-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpectrumLimits.lean#L56-L91

import Definitions.hex_15.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
import Definitions.hex_0d.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits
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
open LateralTheory LateralTheory.E LateralTheory.E.LevelsGenPf
open LateralTheory.E.CechLevelsPf LateralTheory.E.LevelsPf

theorem LateralTheory.E.LevelsGenPf.LevelsGen_of (hT : TensCop) (hQ : QuotCop) (hS : SpecLim) : LevelsGen := by sorry
