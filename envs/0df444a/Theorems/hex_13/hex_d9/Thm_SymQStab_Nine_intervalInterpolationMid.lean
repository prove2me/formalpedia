-- Prove2me | Theorems.hex_13.hex_d9.Thm_SymQStab_Nine_intervalInterpolationMid
-- name    : SymQStab.Nine.intervalInterpolationMid
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T04:25:53.543062+00:00
-- url     : https://prove2.me/theorems/13d92a8a-8770-5104-ad67-e47939817b2e
-- title:
--   Strict $q$-stability interpolation on $[2, 3]$
-- statement:
--   This theorem establishes strict symmetric $q$-stability on the subinterval $q \in [2, 3]$ for every balanced Boolean non-dictator.
--
--   Let $N \ge 0$, let $f : \{\pm 1\}^N \to \{\pm 1\}$ be a balanced Boolean function that is not a dictator, and let $\rho \in (0, 1)$. For every $q \in [2, 3]$, we have
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[S_q(T_\rho f(x))\bigr] < S_q(\rho).
--   $$
--
--   This holds unconditionally from Parseval's identity and the concavity of $u \mapsto S_q(\sqrt{u})$ on $[0, 1]$ for $q \in [2, 3]$, and together with the $q \in [3, 9]$ bound reduces `SymQStab.Nine.intervalInterpolationHigh`.
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.10 (intervalInterpolation, 2 <= q <= 3 regime)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp Sq)

theorem SymQStab.Nine.intervalInterpolationMid :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      ∀ q : ℝ, 2 ≤ q → q ≤ 3 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  sorry
