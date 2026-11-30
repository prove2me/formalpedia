-- Prove2me | Theorems.hex_27.hex_84.Thm_PositivityTheory_RgUd_CellA_weyl_shuffle_val
-- name    : PositivityTheory.RgUd.CellA.weyl_shuffle_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:52:20.136286+00:00
-- url     : https://prove2.me/theorems/2784e049-f54b-5afb-87cf-2ea6cd4bbee4
-- title:
--   Cell A: weyl shuffle val
-- statement:
--   The Cell A construction uses the weyl shuffle val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L26-L35

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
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

theorem PositivityTheory.RgUd.CellA.weyl_shuffle_val (j : Fin (r + m)) : (w2 r m j : ℕ) = if (j : ℕ) < m then r + j else j - m := by sorry
