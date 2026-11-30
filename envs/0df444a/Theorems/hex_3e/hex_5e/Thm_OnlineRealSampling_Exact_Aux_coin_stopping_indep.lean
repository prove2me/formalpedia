-- Prove2me | Theorems.hex_3e.hex_5e.Thm_OnlineRealSampling_Exact_Aux_coin_stopping_indep
-- name    : OnlineRealSampling.Exact.Aux.coin_stopping_indep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:53.21153+00:00
-- url     : https://prove2.me/theorems/3e5eadea-aa23-5fe0-b266-36383b42672f
-- title:
--   Strong Markov property of fair bits
-- statement:
--   Let $\omega=(\omega_j)_{j\ge0}$ be i.i.d. fair bits and let $\tau$ be a stopping time with values in $\mathbb N\cup\{\text{undefined}\}$: whenever $\tau(\omega)=n$ and $\omega'$ agrees with $\omega$ on the first $n$ positions, $\tau(\omega')=n$. Let $E$ be an event decided before $\tau$: for $\omega\in E$, $\tau(\omega)=n$ is defined and every $\omega'$ agreeing with $\omega$ on the first $n$ positions lies in $E$. Then $E$ is measurable and, for every measurable set $A$ of bit sequences,
--
--   $$\Pr\big[E\ \cap\ \{(\omega_{\tau+j})_{j\ge0}\in A\}\big]=\Pr[E]\,\Pr[A].$$
--
--   Thus the bits after a stopping time are again fair and independent of everything decided before it.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Section 6, proof of Proposition 6.1 (fresh bits after each iteration)

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Strong Markov property of fair bits at a stopping time `τ`: an event `E` decided by the bits
before `τ` is measurable and independent of the bit sequence after `τ`. -/
theorem coin_stopping_indep (τ : (ℕ → Bool) → Option ℕ)
    (hτ : ∀ ω n, τ ω = some n → ∀ ω' : ℕ → Bool, (∀ j, j < n → ω' j = ω j) → τ ω' = some n)
    (E : Set (ℕ → Bool))
    (hE : ∀ ω ∈ E, ∃ n, τ ω = some n ∧
      ∀ ω' : ℕ → Bool, (∀ j, j < n → ω' j = ω j) → ω' ∈ E)
    (A : Set (ℕ → Bool)) (hA : MeasurableSet A) :
    MeasurableSet E ∧
      coinMeasure {ω | ω ∈ E ∧ ∃ n, τ ω = some n ∧ (fun j => ω (n + j)) ∈ A} =
        coinMeasure E * coinMeasure A := by sorry
end OnlineRealSampling.Exact.Aux
