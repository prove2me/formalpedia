-- Prove2me | Theorems.hex_37.hex_8a.Thm_MultidimBFM_theorem_4_7_v2_mech
-- name    : MultidimBFM.theorem_4_7_v2_mech
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:23:53.104075+00:00
-- url     : https://prove2.me/theorems/378af59a-93b6-5a1d-ab29-9bde40dbb36c
-- title:
--   Theorem 4.7 (mechanism part): XOS-BFInExp with $\lambda=1/2$ is budget feasible in expectation and $1/64$-approximate
-- statement:
--   This is the mechanism-design part of Theorem 4.7 of Neogi, Pashkovich and Swamy (Algorithm XOS-BFInExp with $\lambda = 1/2$).
--
--   Setting: there are $n$ items owned by $k \ge 1$ players; player $i$ owns the group $G_i$ of items and has a private cost function $c_i$ on subsets of $G_i$, drawn from a class $C_i$ of monotone normalized cost functions. The buyer has an XOS valuation $v \ge 0$ and a budget $B > 0$. For a report $c$ and a uniformly random split $\omega$ of the players into two halves $U_1, U_2$, the mechanism computes $V_1 = \mathrm{LP}^*_1$ (the LP (1) value on $U_1$), sets the price $\kappa = \lambda V_1 / B$ and the cap $\lambda V_1$, takes an optimal solution $x^*$ of the configuration LP (CDLP) on $U_2$ (given by any selection rule `xsel` satisfying the optimality specification), and outputs a set $T$ drawn with probability $x^*_T$.
--
--   Claim: for every instance and every such optimal LP rule there are payments $\mathrm{pay}(c, T)$ such that the resulting lottery mechanism
--
--   1. is budget feasible in expectation (truthful in expectation, individually rational, no positive transfers, expected total payment at most $B$), and
--   2. for every report $c \in C$, has expected value
--   $$\mathbb E[v(T)] \;\ge\; \frac{\mathrm{OPT}_{\mathrm{Bench}}(v, B, c)}{64}.$$
--
--   This is the first conjunct of `MultidimBFM.theorem_4_7_v2`, split off so it can be proved independently of the polynomial-time clause.
--
--   **Formalization Note.** Identical to the first conjunct of `theorem_4_7_v2`; the lottery is `LotteryMech.mk (bfInExpProb owner v B xsel) pay` from `Def_MultidimBFM_Section4_v2`.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 4.7, p. 18, PDF 19 (first conjunct of MultidimBFM.theorem_4_7_v2)

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_79.hex_e1.Def_MultidimBFM_Section4_v2

namespace MultidimBFM

open SantaClausNSW.MaxMin

theorem theorem_4_7_v2_mech :
    ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B →
      ∀ (xsel : Split k → Profile n k → Finset (Fin n) → ℝ), IsBFInExpSel owner C v B (1 / 2) xsel →
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (bfInExpProb owner v B xsel) pay).IsBFInExpectation owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 64 ≤
            (LotteryMech.mk (bfInExpProb owner v B xsel) pay).expValue v c := by sorry

end MultidimBFM
