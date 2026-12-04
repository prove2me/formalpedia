-- Prove2me | Theorems.hex_25.hex_ae.Thm_PiPower_prime_support_bound
-- name    : PiPower.prime_support_bound
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:14.033537+00:00
-- url     : https://prove2.me/theorems/25ae293f-a370-530e-875a-eb43f4c4bbc1
-- title:
--   Approximation of pi with denominators supported on finitely many primes
-- statement:
--   For every finite set $S$ of primes and every $\varepsilon>0$, all sufficiently large positive denominators $q$ supported on $S$ satisfy $$|\pi-p/q|>q^{-(1+\varepsilon)}$$ for every integer numerator $p$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L27-L41

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.prime_support_bound (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / q| := by sorry
