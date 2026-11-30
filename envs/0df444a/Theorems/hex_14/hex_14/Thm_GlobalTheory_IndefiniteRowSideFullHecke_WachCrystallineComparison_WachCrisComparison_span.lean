-- Prove2me | Theorems.hex_14.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WachCrystallineComparison_WachCrisComparison_span
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison.WachCrisComparison.span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:01:46.102427+00:00
-- url     : https://prove2.me/theorems/1414ea62-8685-4129-8497-99974d7ba1e4
-- title:
--   Wach Cris Comparison: span
-- statement:
--   The Wach Cris Comparison construction uses the span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/WachCrystallineComparison.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/WachCrystallineComparison.lean#L74-L77

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_b8.hex_6b.Def_Formalism_CoboundaryTransfers_Statement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachCrystallineComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct

theorem GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison.WachCrisComparison.span {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
    {H : LocHW l P} {F : LocFon l P AI H} {C : LocCmpT l P AI H F}
    (hc : WachCrisComparison l P AI H F C) : WachCrisComparisonSpan l P AI H F C := by sorry
