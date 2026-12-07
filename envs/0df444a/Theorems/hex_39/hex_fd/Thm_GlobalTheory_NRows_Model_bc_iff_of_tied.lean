-- Prove2me | Theorems.hex_39.hex_fd.Thm_GlobalTheory_NRows_Model_bc_iff_of_tied
-- name    : GlobalTheory.NRows.Model.bc_iff_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:00:01.539759+00:00
-- url     : https://prove2.me/theorems/39fdef38-3534-596b-a658-0053b7599fa3
-- title:
--   Model: bc iff of tied
-- statement:
--   The Model construction uses the bc iff of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean#L183-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean#L183-L187

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy

theorem GlobalTheory.NRows.Model.bc_iff_of_tied {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} (T : Tied hL D) :
    SphericalInertData.Conclusion1 D ↔ ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ π : D.nbc.AU j, SphericalInertData.SphInert D.nd D.naut D.nbc j π →
      ∃ Pa, SphericalInertData.IsBC D.nd D.naut D.nbc j π Pa := by sorry
