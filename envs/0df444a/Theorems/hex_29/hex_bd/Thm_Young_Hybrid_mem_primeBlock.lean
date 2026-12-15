-- Prove2me | Theorems.hex_29.hex_bd.Thm_Young_Hybrid_mem_primeBlock
-- name    : Young.Hybrid.mem_primeBlock
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:06.041033+00:00
-- url     : https://prove2.me/theorems/29bd5887-bcd7-5aa7-adbf-0c0d98eaf7f7
-- title:
--   Description of the prime block
-- statement:
--   If $p$ lies in the prime block for $(P,k)$ with $P\ge0$, then $p$ is prime, $p\nmid k$ and $P<p\le 8P$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PrimeBlock`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/PrimeBlock.lean#L22-L30

import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.mem_primeBlock {P : ℝ} (hP : 0 ≤ P) {k p : ℕ} (hp : p ∈ primeBlock P k) :
    p.Prime ∧ ¬ p ∣ k ∧ P < p ∧ (p : ℝ) ≤ 8 * P := by sorry
