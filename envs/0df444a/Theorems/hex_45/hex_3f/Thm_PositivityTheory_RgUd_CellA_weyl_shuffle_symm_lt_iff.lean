-- Prove2me | Theorems.hex_45.hex_3f.Thm_PositivityTheory_RgUd_CellA_weyl_shuffle_symm_lt_iff
-- name    : PositivityTheory.RgUd.CellA.weyl_shuffle_symm_lt_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:51.624111+00:00
-- url     : https://prove2.me/theorems/453f9f22-badf-50e4-9c7b-a8ae0d8b4787
-- title:
--   Cell A: weyl shuffle symm lt iff
-- statement:
--   The Cell A construction uses the weyl shuffle symm lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L64-L69

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.CellA.weyl_shuffle_symm_lt_iff (i : Fin (r + m)) :
    ((w2 r m).symm i : ℕ) < m ↔ blk (stdBlocks (dd r m) (hdd r m)) i = 1 := by sorry
