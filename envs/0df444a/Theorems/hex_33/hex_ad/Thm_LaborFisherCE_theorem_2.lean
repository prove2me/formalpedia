-- Prove2me | Theorems.hex_33.hex_ad.Thm_LaborFisherCE_theorem_2
-- name    : LaborFisherCE.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:38.049196+00:00
-- url     : https://prove2.me/theorems/33ad62ca-2eb5-5e65-af50-761b243fa194
-- title:
--   Theorem 2 — Algorithm 1 with λ = 1 − 0.09k⁻⁴ reaches equilibrium prices after 100k⁷(log ϕ₁ + 4 log k) iterations, with polynomially many operations
-- statement:
--   There are constants $C,D$ such that the following holds. Take any linear labor market satisfying the standing assumptions, Assumption 1 and Section 4's integrality of $B$, $E$, and any threshold $\varepsilon>0$. Run Algorithm 1 with $\lambda=1-0.09k^{-4}$ and let $T=100k^7(\log\phi_1+4\log k)$.
--   1. $\phi_1\le(\sum_iB_i)^2+(\sum_jE_j)^2$.
--   2. In every run, the prices at every Step-1 test (or return) after more than $T$ completed iterations are competitive equilibrium prices; and if $\varepsilon<1/k$, every returned price is a competitive equilibrium price.
--   3. In every run, every state up to the Step-1 test after $\lfloor T\rfloor+1$ completed iterations has performed at most $C\,(1+n+m+k+\log\max_iB_i+\log\max_jE_j)^D$ arithmetic operations.
--   4. No run gets stuck before returning.
--
--   Differences from the source:
--   - encoding: Algorithm 1 with its nondeterministic choices ('there exists i, ℓ, ℓ′', ties in argmax) → the transition relation `Step M ε lam` from `AlgState.init M`; the claim holds for every reachable state (every run); reason: a nondeterministic algorithm is the set of its runs; each transition is one printed step
--   - reading: after t > 100k⁷(log ϕ_1 + 4 log k) iterations, the output prices of Algorithm 1 are equilibrium prices (no threshold ε given) → for every ε > 0: prices at every Step-1 test or return after more than T completed iterations are CE prices; and for ε < 1/k every returned price is a CE price; reason: whether the run returns at iteration T depends on ε, which the theorem leaves open; the first clause holds for every ε (Lemma 4 drives the surpluses below 1/k², then the integrality argument of Lemma 6 applies); the second is Lemma 6's threshold (PDF 15). Excluded case: for ε ≥ 1/k a run may return before T with non-equilibrium prices, which the second clause does not cover
--   - reading: the total number of arithmetic operations is O(poly(m, n, k, log max_i B_i, log max_j E_j)) → ∃ C D (before the instance): ops ≤ C(1 + n + m + k + log max B + log max E)^D at every state with iter ≤ T + 2, and every non-returned state has a successor; reason: O(poly(·)) is an existential polynomial bound; it bounds the operations needed to reach the equilibrium prices of clause 2, and with clause 4 every run gets there
--   - encoding: arithmetic operations → unit-cost exact real arithmetic, (n + m + 1)(k + 1)³ operations charged per transition (Def_LaborFisherCE_Algorithm1); reason: any per-transition charge polynomial in (n, m, k) yields an equivalent existential bound
--   - encoding: log, max_i B_i → Real.log (natural), ⨆ i, B i over the nonempty Fin n; reason: the base of the logarithm changes only constants; the iSup of a finite nonempty family is its maximum; ϕ_1 = 0 gives Real.log 0 = 0, where the initial flows already clear
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: Section 4 standing assumption: budgets and earning requirements integral (p. 11), not repeated in the statement → hypothesis `M.IntegralEndowments`; reason: p. 11: 'Without loss of generality, we assume all budgets … and earning requirements … are integral'
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 2, p. 15

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1

/-!
# Theorem 2 — Algorithm 1 reaches exact equilibrium prices with polynomially many operations

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 2, p. 15.

"When `λ = 1 − 0.09k⁻⁴`, after `t > 100k⁷(log ϕ_1 + 4 log k)` iterations, the output prices of
Algorithm 1 are equilibrium prices, where `ϕ_1 ≤ (Σ_i B_i)² + (Σ_j E_j)²`. The total number of
arithmetic operations is `O(poly(m, n, k, log max_i B_i, log max_j E_j))`."

**Formalization Note.**
* Algorithm 1 is the transition system `Step M ε (lamStar k)` with the operation count `ops`
  (unit-cost real arithmetic; see `Def_LaborFisherCE_Algorithm1`). Every clause holds for every
  run (every reachable state) and every threshold `ε > 0`.
* `T = iterBound M = 100 k⁷ (log ϕ_1 + 4 log k)` with `ϕ_1 = potential (init M)` and the natural
  logarithm (`Real.log 0 = 0` only matters when `ϕ_1 = 0`, where the initial flows already clear
  the market). A state at the Step-1 test (or returned) with `iter = t + 1` has completed `t`
  iterations.
* Reading of "after `t > T` iterations, the output prices are equilibrium prices": (ii) the prices
  of every Step-1 test (or return) after more than `T` completed iterations are equilibrium
  prices — whether or not the run returns there, which depends on `ε` — and (ii') when
  `ε < 1/k` (Lemma 6's threshold) every returned price is an equilibrium price. For `ε ≥ 1/k` a
  run may return earlier with prices that are not equilibrium prices; (ii') excludes that case
  and (ii) covers all `ε`.
* "Total number of arithmetic operations is `O(poly(m, n, k, log max B, log max E))`": (iii) there
  are constants `C, D` (fixed before the instance) such that every state of every run up to the
  Step-1 test after `⌊T⌋ + 1` completed iterations (`iter ≤ T + 2`) has `ops ≤
  C (1 + n + m + k + log max_i B_i + log max_j E_j)^D`; with (iv) — a run never gets stuck before
  returning — this bounds the operations needed to reach the equilibrium prices of (ii).
  `max_i B_i` is `⨆ i, B i` over the nonempty finite index `Fin n` (`n ≥ 1`), i.e. the maximum;
  with integral `B_i > 0` its logarithm is `≥ 0`.
* Hypotheses: standing assumptions, Assumption 1, Section 4's integral `B`, `E` (p. 11).
-/

namespace LaborFisherCE

open Finset

/-- **Theorem 2** (arXiv:2606.15060v1, p. 15): with `λ = 1 − 0.09 k⁻⁴`, (i) `ϕ_1 ≤ (Σ B)² + (Σ E)²`;
(ii) in every run, the prices at every Step-1 test after more than `T = 100k⁷(log ϕ_1 + 4 log k)`
completed iterations are equilibrium prices, and (ii') if `ε < 1/k` every returned price is; (iii)
the arithmetic operations up to the Step-1 test after `⌊T⌋ + 1` iterations are bounded by a fixed
polynomial in `m, n, k, log max B, log max E`; (iv) no run gets stuck before returning. -/
theorem theorem_2 :
    ∃ C D : ℕ, ∀ (n m k : ℕ) (M : LinearMarket n m k), M.Standing → M.Assumption1 →
      M.IntegralEndowments → ∀ ε : ℝ, 0 < ε →
        potential (AlgState.init M) ≤ (∑ i, M.B i) ^ 2 + (∑ j, M.E j) ^ 2 ∧
        ∀ s : AlgState n m k, Reachable M ε (lamStar k) s →
          (((s.phase = Phase.check ∨ s.phase = Phase.done) ∧ iterBound M < (s.iter : ℝ) - 1) →
              M.IsCEPrice s.p) ∧
          ((s.phase = Phase.done ∧ ε < 1 / (k : ℝ)) → M.IsCEPrice s.p) ∧
          ((s.iter : ℝ) ≤ iterBound M + 2 →
              (s.ops : ℝ) ≤ C * (1 + n + m + k + Real.log (⨆ i, M.B i) +
                Real.log (⨆ j, M.E j)) ^ D) ∧
          (s.phase ≠ Phase.done → ∃ s', Step M ε (lamStar k) s s') := by sorry

end LaborFisherCE
