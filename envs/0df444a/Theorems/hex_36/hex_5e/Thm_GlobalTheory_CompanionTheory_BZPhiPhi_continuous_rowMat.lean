-- Prove2me | Theorems.hex_36.hex_5e.Thm_GlobalTheory_CompanionTheory_BZPhiPhi_continuous_rowMat
-- name    : GlobalTheory.CompanionTheory.BZPhiPhi.continuous_rowMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:58:03.978469+00:00
-- url     : https://prove2.me/theorems/365e0995-fb81-5ae8-a003-75d88e8f874f
-- title:
--   BZPhi Phi: continuous row Mat
-- statement:
--   The BZPhi Phi construction uses the continuous row Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvMemQOfRowQEq.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvMemQOfRowQEq.lean#L70-L84

import Mathlib
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_92.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvMemQOfRowQEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPhi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPhi.continuous_rowMat (n : ℕ) : Continuous (rowMat (k := k) n) := by sorry
