-- Prove2me | Theorems.hex_06.hex_ac.Thm_CrystallineSemistableComparison_GlueE_lim_smul_val
-- name    : CrystallineSemistableComparison.GlueE.lim_smul_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:58.114521+00:00
-- url     : https://prove2.me/theorems/06ac6018-a41e-565a-81b8-3d46c9d25c1d
-- title:
--   Glue E: lim smul val
-- statement:
--   The Glue E construction uses the lim smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/TowerSmulZero.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/TowerSmulZero.lean#L46-L46

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueE

theorem CrystallineSemistableComparison.GlueE.lim_smul_val {R : Type} [CommRing R] (S : Sys.{w} R) (c : R) (x : S.lim) (n : ℕ) : (c • x).1 n = c • x.1 n := by sorry
