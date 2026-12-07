-- Prove2me | Theorems.hex_37.hex_a0.Thm_GlobalTheory_T_lintegral_majorant_fiber_bound
-- name    : GlobalTheory.T.lintegral_majorant_fiber_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:46:59.112407+00:00
-- url     : https://prove2.me/theorems/37a080d1-97fc-5782-adf9-a37af0e93276
-- title:
--   T: lintegral majorant fiber bound
-- statement:
--   The T construction uses the lintegral majorant fiber bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantFiberBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantFiberBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5c.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBound
import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_03.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_majorant_fiber_bound : ∀ (ε K : ℝ), 0 < ε → 0 ≤ K → (∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern (2 * ε) T₀ z) ≤ ENNReal.ofReal K) → ∀ N : ℕ, 2 * ε ≤ N → ∀ (h : M22) (a b : ℂ), a ≠ 0 → 0 < dt h → 0 < ‖eta h‖ → ∫⁻ t : ℂ, ENNReal.ofReal (jm N h t a b) ≤ ENNReal.ofReal (K * ‖a‖ ^ (-ε) * dt h ^ (-2 + ε) * ‖eta h‖ ^ (-2 + 2 * ε) * ((1 + ‖h‖) ^ N)⁻¹ * ((1 + ‖b‖ * ‖eta h‖) ^ N)⁻¹) := by sorry
