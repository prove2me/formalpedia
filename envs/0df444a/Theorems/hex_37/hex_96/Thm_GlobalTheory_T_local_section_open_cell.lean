-- Prove2me | Theorems.hex_37.hex_96.Thm_GlobalTheory_T_local_section_open_cell
-- name    : GlobalTheory.T.local_section_open_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:32.344255+00:00
-- url     : https://prove2.me/theorems/379680e3-d7d8-56c2-ad2a-0636776808c2
-- title:
--   T: local section open cell
-- statement:
--   The T construction uses the local section open cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionOpenCellStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionOpenCellStatement.lean#L7-L8

import Mathlib
import Definitions.hex_63.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCell
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_f4.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCellStatement
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_section_open_cell : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ} (h : (i + 1) + t = i + t + 1), LocSec (parab k (two (stdSum h))) (Mir k (i + t)) (wGL k h) := by sorry
