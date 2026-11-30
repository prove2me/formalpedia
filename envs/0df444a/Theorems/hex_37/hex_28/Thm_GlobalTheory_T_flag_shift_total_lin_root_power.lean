-- Prove2me | Theorems.hex_37.hex_28.Thm_GlobalTheory_T_flag_shift_total_lin_root_power
-- name    : GlobalTheory.T.flag_shift_total_lin_root_power
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:06:22.082189+00:00
-- url     : https://prove2.me/theorems/37285059-6508-4558-a48d-2ff2abcc7973
-- title:
--   T: flag shift total lin root power
-- statement:
--   The T construction uses the flag shift total lin root power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagShiftTotalLinRootPowerStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagShiftTotalLinRootPowerStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c4.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalLinRootPower
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_05.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalLinRootPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_shift_total_lin_root_power : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (τ : Ψ) (u : Wt Ψ N), Sh j τ (linRoot u ^ (dimFl Ψ N + 1)) = -(((dimFl Ψ N : ℝ) + 1) * flagDeg u * ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u τ i) ∧ Tot τ (linRoot u ^ (dimFl Ψ N + 1)) = -(((dimFl Ψ N : ℝ) + 1) * flagDeg u * ∑ i, u τ i) := by sorry
