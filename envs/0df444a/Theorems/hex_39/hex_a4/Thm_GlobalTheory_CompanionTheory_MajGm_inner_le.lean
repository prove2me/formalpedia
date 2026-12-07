-- Prove2me | Theorems.hex_39.hex_a4.Thm_GlobalTheory_CompanionTheory_MajGm_inner_le
-- name    : GlobalTheory.CompanionTheory.MajGm.inner_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:25.61534+00:00
-- url     : https://prove2.me/theorems/39a42d9b-f6b9-5eaa-8ffb-a0cbe16c2820
-- title:
--   Maj Gm: inner le
-- statement:
--   The Maj Gm construction uses the inner le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L102-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L102-L163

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

theorem GlobalTheory.CompanionTheory.MajGm.inner_le (ε K β : ℝ) (m : ℕ) (hε : 0 < ε) (hK : 0 ≤ K) (hβ : 0 < β)
    (hker : ∫⁻ z : ℂ, ENNReal.ofReal (kern ε β z) ≤ ENNReal.ofReal K) (hm : 2 * ε ≤ m)
    (u x : ℂ) :
    ∫⁻ v : ℂ, ∫⁻ y : ℂ, ENNReal.ofReal (gm ε β m ![![u, x], ![v, y]]) ≤
      ENNReal.ofReal (β ^ (-ε) * Real.pi * K) * ENNReal.ofReal (kern ε 1 u) *
        ENNReal.ofReal (((1 + ‖x‖) ^ m)⁻¹) := by sorry
