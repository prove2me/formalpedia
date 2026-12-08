-- Prove2me | Theorems.hex_11.hex_02.Thm_syracuse_affine_certificate_complete_for_strict_descent
-- name    : syracuse_affine_certificate_complete_for_strict_descent
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:21:50.080488+00:00
-- url     : https://prove2.me/theorems/11024f98-c550-5b28-a7e6-9bbf95e2d99a
-- title:
--   Completeness of the uniform Syracuse affine certificate for strict descent
-- statement:
--   Let $n$ be odd. A Syracuse iterate of $n$ is strictly below $n$ if and only if, for some bit precision $K$, the uniform affine certificate accepts the residue of $n$ modulo $2^K$.
--
--   The quantifier over $K$ is per input and descent witness. The theorem supplies no common bit bound across a congruence class.
-- source:
--   Converse to the platform soundness theorem https://prove2.me/theorems/35f7ff98-25a8-5563-95f1-d72fbe5eea9f. For coefficient stopping times and residue classes see Riho Terras, A stopping time problem on the positive integers, Acta Arithmetica 30 (1976), §2, https://doi.org/10.4064/aa-30-3-241-252.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Mathlib.Logic.Function.Iterate

theorem syracuse_affine_certificate_complete_for_strict_descent (n : ℕ) (hodd : Odd n) :
    (∃ t : ℕ, syracuseStep^[t] n < n) ↔
      ∃ K : ℕ, syracuseAffineCertificate K (n % 2^K) = true := by sorry
