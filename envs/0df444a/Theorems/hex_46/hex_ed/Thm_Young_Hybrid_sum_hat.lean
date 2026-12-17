-- Prove2me | Theorems.hex_46.hex_ed.Thm_Young_Hybrid_sum_hat
-- name    : Young.Hybrid.sum_hat
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:31.732704+00:00
-- url     : https://prove2.me/theorems/46ede2b8-829e-5bbf-bb80-ee8a8d36c8b0
-- title:
--   The hats at floor(t/T') and floor(t/T') + 1 add up to 1
-- statement:
--   The hats at $\lfloor t/T'\rfloor $ and $\lfloor t/T'\rfloor  + 1$ add up to $1$; all others vanish.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilBlocks`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilBlocks.lean#L46-L78

import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

set_option maxHeartbeats 10000000
open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_hat {T' : ℝ} (hT : 0 < T') (t : ℝ) {A : Finset ℤ} (hA : ⌊t / T'⌋ ∈ A)
    (hA' : ⌊t / T'⌋ + 1 ∈ A) : ∑ m ∈ A, hat T' m t = 1 := by sorry
