-- Prove2me | Theorems.hex_2b.hex_0f.Thm_Young_Hybrid_LFunction_growth
-- name    : Young.Hybrid.LFunction_growth
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.035916+00:00
-- url     : https://prove2.me/theorems/2b0fd7f3-abc0-52bc-97e4-51504938dfa5
-- title:
--   Polynomial growth of L(s, chi)
-- statement:
--   **Polynomial growth of $L(s, \chi )$** for $\chi  \ne  1$: $|L(s, \chi )| \le  C (1 + |s|)^2$ on $Re s \ge  -1/2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L374-L385

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem Young.Hybrid.LFunction_growth {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → ‖DirichletCharacter.LFunction χ s‖ ≤ C * (1 + ‖s‖) ^ 2 := by sorry
