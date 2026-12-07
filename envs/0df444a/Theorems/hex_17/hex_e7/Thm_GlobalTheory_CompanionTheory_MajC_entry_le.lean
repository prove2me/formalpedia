-- Prove2me | Theorems.hex_17.hex_e7.Thm_GlobalTheory_CompanionTheory_MajC_entry_le
-- name    : GlobalTheory.CompanionTheory.MajC.entry_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:33.043176+00:00
-- url     : https://prove2.me/theorems/17e75f33-db11-523b-b6de-b9c3a9f7542b
-- title:
--   Maj C: entry le
-- statement:
--   The Maj C construction uses the entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantLeSumSwap.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantLeSumSwap.lean#L99-L100

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC

theorem GlobalTheory.CompanionTheory.MajC.entry_le (h : M22) (i j : Fin 2) : ‖h i j‖ ≤ ‖h‖ := by sorry
