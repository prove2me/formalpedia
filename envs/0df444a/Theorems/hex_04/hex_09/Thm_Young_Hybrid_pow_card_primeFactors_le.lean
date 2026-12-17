-- Prove2me | Theorems.hex_04.hex_09.Thm_Young_Hybrid_pow_card_primeFactors_le
-- name    : Young.Hybrid.pow_card_primeFactors_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:26.427483+00:00
-- url     : https://prove2.me/theorems/04091ba6-fc43-5171-ab23-9d8bfdfe4738
-- title:
--   For B >= 1 and eps > 0, B^{omega(n)} <= K n^eps for all n != 0
-- statement:
--   For $B \ge  1$ and $\varepsilon  > 0$, $B^{ω(n)} \le  K n^\varepsilon $ for all $n \ne  0$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L34-L66

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.pow_card_primeFactors_le {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → B ^ n.primeFactors.card ≤ K * (n : ℝ) ^ ε := by sorry
