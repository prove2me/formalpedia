-- Prove2me | Theorems.hex_1b.hex_fb.Thm_GlobalTheory_CompanionTheory_RgFl_stSepMove
-- name    : GlobalTheory.CompanionTheory.RgFl.stSepMove
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:12:45.73448+00:00
-- url     : https://prove2.me/theorems/1bfb516f-2181-5d12-b219-37dde60e1b6e
-- title:
--   Rg Fl: st Sep Move
-- statement:
--   The Rg Fl construction uses the st Sep Move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SeparatedMovingStatement.lean#L24-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SeparatedMovingStatement.lean#L24-L65

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5c.hex_53.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SeparatedMovingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFl
variable {G G' : Type} [Group G] [Group G']

theorem GlobalTheory.CompanionTheory.RgFl.stSepMove : StSepMove := by sorry
