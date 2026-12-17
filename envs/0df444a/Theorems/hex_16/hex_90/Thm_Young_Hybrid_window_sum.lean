-- Prove2me | Theorems.hex_16.hex_90.Thm_Young_Hybrid_window_sum
-- name    : Young.Hybrid.window_sum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.197598+00:00
-- url     : https://prove2.me/theorems/16900233-bf7e-5558-8819-04cfcd569416
-- title:
--   Sums over a window of length N of an N-periodic sequence do not depend on the window
-- statement:
--   Sums over a window of length $N$ of an $N$-periodic sequence do not depend on the window.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L26-L39

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {N : ℕ} (f : ℕ → ℂ)

theorem Young.Hybrid.window_sum {g : ℕ → ℂ} (hg : ∀ n, g (n + N) = g n) (n : ℕ) :
    ∑ k ∈ range N, g (n + k) = ∑ k ∈ range N, g k := by sorry
