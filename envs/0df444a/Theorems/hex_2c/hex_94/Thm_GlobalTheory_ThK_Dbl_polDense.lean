-- Prove2me | Theorems.hex_2c.hex_94.Thm_GlobalTheory_ThK_Dbl_polDense
-- name    : GlobalTheory.ThK.Dbl.polDense
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:11:41.326568+00:00
-- url     : https://prove2.me/theorems/2c949758-adfb-5c3d-9a13-0a4da3968ba2
-- title:
--   Dbl: pol Dense
-- statement:
--   The Dbl construction uses the pol Dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/PolDense.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/PolDense.lean#L11-L35

import Mathlib
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_bd.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels

theorem GlobalTheory.ThK.Dbl.polDense : PositivityTheory.ThKG.PolDense := by sorry
