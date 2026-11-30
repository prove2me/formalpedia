-- Prove2me | Theorems.hex_19.hex_6f.Thm_PositivityTheory_RgUd_CellA_blk_two
-- name    : PositivityTheory.RgUd.CellA.blk_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:54.240148+00:00
-- url     : https://prove2.me/theorems/196fdcf9-4a62-545c-b1e7-6a391565ee44
-- title:
--   Cell A: blk two
-- statement:
--   The Cell A construction uses the blk two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L12-L20

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RgUd_CellA_hdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {r m : ℕ}

theorem PositivityTheory.RgUd.CellA.blk_two (i : Fin (r + m)) :
    blk (stdBlocks (dd r m) (hdd r m)) i = if (i : ℕ) < r then 0 else 1 := by sorry
