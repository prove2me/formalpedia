-- Prove2me | Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable
-- name    : SwitchingRegret.Dyadic.cont_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:10.665152+00:00
-- url     : https://prove2.me/theorems/1daa7134-954a-4175-86a6-a48763607f7a
-- title:
--   Measurability of the continuation statistics
-- statement:
--   For a fixed loss table $\ell$, comparator $u$, epoch index $j$ and start round $\tau$, the following functions of the epoch seed $\xi$ are measurable: the continuation credit $C^{\rm cont}_{j,n}$ for each $n$; the stopping round $\rho_j$; the stopped regret $\sum_{t=\tau}^{\rho_j}\langle q_t-e_{u_t},\ell_t\rangle$; the stopped length $\rho_j-\tau+1$; the stopped advantage $\sum_{J\in\mathcal D_j(\rho_j)}A_J(\rho_j)$; $W_j(n)$; $\Gamma_j$; the maximal negative credit $F_j$; $\sum_{J\in\mathcal D_j(n)}A_J(n)$; $\sum_{t=\tau}^nD_t$; each $A_J(n)$; and, for every fixed interval family and arm-penalty weights, the true and estimated family advantages and the arm penalty $\sum_J(\alpha/\eta_J)\log g_J$.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Section 4 and Appendix A (quantities $C^{\rm cont}_{j,n}$, $\rho_j$, $A_J(n)$, $W_j(n)$, $\Gamma_j$, $F_j$, $D_t$)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem cont_measurable {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) :
    (∀ n, Measurable fun xi : EpochSeed T => continuationCredit ell j tau xi n) ∧
      Measurable (fun xi : EpochSeed T => rho ell j tau xi) ∧
      Measurable (fun xi : EpochSeed T => stoppedRegret ell u j tau xi) ∧
      Measurable (fun xi : EpochSeed T => stoppedLength ell j tau xi) ∧
      Measurable (fun xi : EpochSeed T => stoppedAdvantage ell u j tau xi) ∧
      (∀ n, Measurable fun xi : EpochSeed T => W ell u j tau xi n) ∧
      Measurable (fun xi : EpochSeed T => Gamma K T j tau xi) ∧
      Measurable (fun xi : EpochSeed T => negativeCredit ell j tau xi) ∧
      (∀ n, Measurable fun xi : EpochSeed T => advantageSum ell u j tau xi n) ∧
      (∀ n, Measurable fun xi : EpochSeed T => denominatorSum ell j tau xi n) ∧
      (∀ J n, Measurable fun xi : EpochSeed T => advantage ell u j tau xi J n) ∧
      (∀ (family : Finset (Dyad T)) n,
        Measurable fun xi : EpochSeed T => familyAdvantage ell u j tau xi family n) ∧
      (∀ (family : Finset (Dyad T)) n,
        Measurable fun xi : EpochSeed T => estimatedAdvantage ell u j tau xi family n) ∧
      (∀ (family : Finset (Dyad T)) (g : Dyad T → ℝ),
        Measurable fun xi : EpochSeed T => armPenalty (K := K) j xi family g) := by sorry

end SwitchingRegret.Dyadic
