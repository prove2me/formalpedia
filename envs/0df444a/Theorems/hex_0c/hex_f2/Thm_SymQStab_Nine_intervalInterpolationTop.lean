-- Prove2me | Theorems.hex_0c.hex_f2.Thm_SymQStab_Nine_intervalInterpolationTop
-- name    : SymQStab.Nine.intervalInterpolationTop
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T04:25:54.392857+00:00
-- url     : https://prove2.me/theorems/0cf24adf-c4e3-583f-882e-b33b185f9f0e
-- title:
--   Strict $q$-stability interpolation on $[3, 9]$ from $q = 9$
-- statement:
--   This theorem establishes strict symmetric $q$-stability on the subinterval $q \in [3, 9]$ from the $q = 9$ bound.
--
--   Let $N \ge 0$, let $f : \{\pm 1\}^N \to \{\pm 1\}$ be a balanced Boolean function that is not a dictator, and let $\rho \in (0, 1)$. Assuming $\mathbb{E}[S_9(T_\rho f)] < S_9(\rho)$, for every $q \in [3, 9]$ we have
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[S_q(T_\rho f(x))\bigr] < S_q(\rho).
--   $$
--
--   Together with the $q \in [2, 3]$ bound, this reduces `SymQStab.Nine.intervalInterpolationHigh`.
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.10 (intervalInterpolation, 3 <= q <= 9 regime)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp Sq)

theorem SymQStab.Nine.intervalInterpolationTop :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      (expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ) →
      ∀ q : ℝ, 3 ≤ q → q ≤ 9 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  sorry
