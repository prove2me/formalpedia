-- Prove2me | Theorems.hex_1d.hex_e6.Thm_ElliottHalberstam_residueRMS_saving
-- name    : ElliottHalberstam.residueRMS_saving
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:28.111079+00:00
-- url     : https://prove2.me/theorems/1de617ab-a4cd-5680-8cbf-64b25ac6b6c8
-- title:
--   Unconditional RMS analogue of the ψ statement at every fixed level below 1
-- statement:
--   Unconditional RMS analogue of the ψ statement at every fixed level below 1.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ResidueMeanSquare.lean#L130-L166

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.residueRMS_saving {θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, residueRMS x q ≤ C * x / Real.log x ^ A := by sorry
