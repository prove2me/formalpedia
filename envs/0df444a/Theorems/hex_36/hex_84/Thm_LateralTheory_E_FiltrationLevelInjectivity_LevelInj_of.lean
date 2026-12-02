-- Prove2me | Theorems.hex_36.hex_84.Thm_LateralTheory_E_FiltrationLevelInjectivity_LevelInj_of
-- name    : LateralTheory.E.FiltrationLevelInjectivity.LevelInj_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:35:59.567858+00:00
-- url     : https://prove2.me/theorems/36846581-badc-568a-8782-4669cd16d12a
-- title:
--   Filtration Level Injectivity: Level Inj of
-- statement:
--   The Filtration Level Injectivity construction uses the Level Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltrationLevelInjectivity.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltrationLevelInjectivity.lean#L83-L89

import Definitions.hex_68.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_RelDescPf
import Definitions.hex_aa.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelInjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.FiltrationLevelInjectivity

theorem LateralTheory.E.FiltrationLevelInjectivity.LevelInj_of (hF : Filt) (hL : LvlRel) : LateralTheory.E.RelDescPf.LevelInj := by sorry
