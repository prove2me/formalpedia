-- Prove2me | Theorems.hex_13.hex_c3.Thm_GlobalTheory_CompanionTheory_MajGm_real_bound
-- name    : GlobalTheory.CompanionTheory.MajGm.real_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:25.664184+00:00
-- url     : https://prove2.me/theorems/13c30647-93b3-510f-8763-f046a61d2f92
-- title:
--   Maj Gm: real bound
-- statement:
--   The Maj Gm construction uses the real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L32-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L32-L66

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajGm

theorem GlobalTheory.CompanionTheory.MajGm.real_bound (ε r : ℝ) (m : ℕ) (hε : 0 < ε) (hm : 2 * ε ≤ m) (hr : 0 < r) :
    r ^ (-4 + ε) * ((1 + r) ^ m)⁻¹ * r ^ 2 ≤ (r ^ 2)⁻¹ * min ((r / 1) ^ ε) ((1 / r) ^ ε) := by sorry
