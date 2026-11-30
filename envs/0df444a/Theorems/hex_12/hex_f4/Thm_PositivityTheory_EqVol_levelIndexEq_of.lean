-- Prove2me | Theorems.hex_12.hex_f4.Thm_PositivityTheory_EqVol_levelIndexEq_of
-- name    : PositivityTheory.EqVol.levelIndexEq_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:24.419149+00:00
-- url     : https://prove2.me/theorems/12f4e04f-c37c-5e93-9e2a-0c32542df396
-- title:
--   Eq Vol: level Index Eq of
-- statement:
--   The Eq Vol construction uses the level Index Eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/IsIsotropicHermitianSetting.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/IsIsotropicHermitianSetting.lean#L123-L127

import Definitions.hex_96.hex_6a.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_IsSelfDualLat
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct

theorem PositivityTheory.EqVol.levelIndexEq_of (h1 : IndexEq) (h2 : LevelCO) (h3 : LevelConj) (h4 : LevelRat) : LevelIndexEq := by sorry
