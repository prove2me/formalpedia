-- Prove2me | Theorems.hex_13.hex_40.Thm_Young_Hybrid_prod_primeFactors_pow_eq
-- name    : Young.Hybrid.prod_primeFactors_pow_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:24.602903+00:00
-- url     : https://prove2.me/theorems/1340a7e8-e251-536d-adbf-5ba90f0ed193
-- title:
--   Lemma prod_primeFactors_pow_eq (module Divisor)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem prod_primeFactors_pow_eq {n : ℕ} (hn : n ≠ 0) :
--       ∏ p ∈ n.primeFactors, p ^ n.factorization p = n
--   ```
--
--   It is used in the proofs of `Young.Hybrid.card_divisors_le_rpow`, `Young.Hybrid.card_smooth_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Divisor`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Divisor.lean#L25-L28

import Mathlib

open Finset Real

theorem Young.Hybrid.prod_primeFactors_pow_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by sorry
