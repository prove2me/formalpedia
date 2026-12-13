-- Prove2me | Theorems.hex_17.hex_53.Thm_ElliottHalberstam_norm_sum_twist_mul_le
-- name    : ElliottHalberstam.norm_sum_twist_mul_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:41:46.690988+00:00
-- url     : https://prove2.me/theorems/17532816-f9d1-50c9-9733-e2ad9bc06dd8
-- title:
--   A general type I bound for Dirichlet convolutions
-- statement:
--   Let $\chi$ be a Dirichlet character modulo $q$, $f, g$ real arithmetic functions, $N \in \mathbb{N}$, and $B$ with $|\sum_{m=1}^{K} g(m)\chi(m)| \le B$ for every $K$. Then
--   $$\Big|\sum_{n=1}^{N}(f * g)(n)\,\chi(n)\Big| \le \Big(\sum_{d=1}^{N}|f(d)|\Big) B .$$
--
--   _Role:_ the template for both type I estimates.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeI.lean#L102-L112

import Mathlib
import Definitions.hex_7e.hex_84.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}

theorem ElliottHalberstam.norm_sum_twist_mul_le (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (N : ℕ)
    {B : ℝ} (hB : ∀ K, ‖∑ m ∈ Ioc 0 K, (g m : ℂ) * χ (m : ZMod q)‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * χ (n : ZMod q)‖ ≤ (∑ d ∈ Ioc 0 N, |f d|) * B := by sorry
