-- Prove2me | Theorems.hex_13.hex_54.Thm_GlobalTheory_Mem_LiteralAutomorphy_rowRatW_of_rowTest
-- name    : GlobalTheory.Mem.LiteralAutomorphy.rowRatW_of_rowTest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T09:46:15.809739+00:00
-- url     : https://prove2.me/theorems/1354a63a-2486-5d64-ae3d-1233166877ad
-- title:
--   Literal Automorphy: row Rat W of row Test
-- statement:
--   The Literal Automorphy construction uses the row Rat W of row Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowRatWOfRowTest.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowRatWOfRowTest.lean#L9-L12

import Mathlib
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowRatW
import Definitions.hex_ef.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HoldsUIff
import Definitions.hex_5c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowRatWOfRowTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy

theorem GlobalTheory.Mem.LiteralAutomorphy.rowRatW_of_rowTest :
    (AtDat fun _ _ _ _ _ _ _ _ z => Formalism.IndefR.Rat.RowTest (z.R.toCx3 z.F)) → RowRatW := by sorry
