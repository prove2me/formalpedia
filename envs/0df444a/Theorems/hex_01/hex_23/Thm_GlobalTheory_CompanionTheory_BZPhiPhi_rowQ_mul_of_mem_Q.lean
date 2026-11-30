-- Prove2me | Theorems.hex_01.hex_23.Thm_GlobalTheory_CompanionTheory_BZPhiPhi_rowQ_mul_of_mem_Q
-- name    : GlobalTheory.CompanionTheory.BZPhiPhi.rowQ_mul_of_mem_Q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:57:52.690857+00:00
-- url     : https://prove2.me/theorems/01230999-3265-570d-83df-dc11c212aa17
-- title:
--   BZPhi Phi: row Q mul of mem Q
-- statement:
--   The BZPhi Phi construction uses the row Q mul of mem Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowQMulOfMemQ.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowQMulOfMemQ.lean#L10-L25

import Mathlib
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_37.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowQMulOfMemQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPhi

theorem GlobalTheory.CompanionTheory.BZPhiPhi.rowQ_mul_of_mem_Q (k : Type) [Field k] (n : ℕ) (q g : Mir k (n + 1)) (hq : q ∈ Q k n) :
    rowQ k n (q * g) = rowQ k n g := by sorry
