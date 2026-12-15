-- Prove2me | Theorems.hex_1f.hex_60.Thm_ElliottHalberstam_vaughan_identity_apply
-- name    : ElliottHalberstam.vaughan_identity_apply
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:18.490883+00:00
-- url     : https://prove2.me/theorems/1f6071ef-51de-59a1-9bda-a11c68e8f3e3
-- title:
--   Vaughan's identity for n > V
-- statement:
--   Vaughan's identity at `n > V`: the term `Λ_{≤V}` drops out.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Vaughan.lean#L57-L72

import Mathlib
import Definitions.hex_d7.hex_33.Def_EH_Vaughan

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam

theorem ElliottHalberstam.vaughan_identity_apply (U V : ℕ) {n : ℕ} (hn : V < n) :
    Λ n = (low (μ : ArithmeticFunction ℝ) U * log) n
        - (low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)) n
        + (high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ)) n := by sorry
