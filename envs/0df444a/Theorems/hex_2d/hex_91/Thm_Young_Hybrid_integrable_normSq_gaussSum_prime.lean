-- Prove2me | Theorems.hex_2d.hex_91.Thm_Young_Hybrid_integrable_normSq_gaussSum_prime
-- name    : Young.Hybrid.integrable_normSq_gaussSum_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.096658+00:00
-- url     : https://prove2.me/theorems/2d91d702-cf87-5605-b027-41889c9c54a1
-- title:
--   Integrability of the squared Gaussian sum
-- statement:
--   For $a>0$, the function $x\mapsto|S_a(x)|^2$ is integrable, where $$S_a(x)=\sum_{n\in s} d_n\,e^{-a(x-\lambda_n)^2}.$$
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Gaussian`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Gaussian.lean#L211-L239

import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid
variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

theorem Young.Hybrid.integrable_normSq_gaussSum_prime {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ ‖gaussSum' s d lam a x‖ ^ 2) := by sorry
