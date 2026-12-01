-- Prove2me | Theorems.hex_1c.hex_45.Thm_ConstRegretMatch_Upper_epoch_chain_markov
-- name    : ConstRegretMatch.Upper.epoch_chain_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:10:51.65743+00:00
-- url     : https://prove2.me/theorems/1c450489-e87c-59a7-b29a-20e9326ca19a
-- title:
--   p. 21 — the epoch queues $(Q^{t_k})_k$ of exhaustive resolving form a Markov chain with kernel $P$
-- statement:
--   Consider the exhaustive resolving policy with inter-action delay $\tau$ and an arbitrary tie-breaking selection $\mathrm{sel}$, started from the empty market, under i.i.d. arrivals with law $\lambda$ ($\lambda_i>0$, $\sum_i\lambda_i=1$). Let $Q^{t_k}$ be its pre-match queue vector at the decision epoch $t_k=k\tau$, and let $P$ be the transition kernel on $\mathbb Z^n_{\ge0}$ that maps a pre-match queue $q$ to the law of $q^++A^\tau$, where $q^+$ is the post-match queue of one resolving step (perform $\mathrm{sel}(q)$, discard the leftovers of the under-demanded types) and $A^\tau$ counts the types of $\tau$ i.i.d. arrivals:
--   $$P(q,\cdot)=\sum_{w\in\{1,\dots,n\}^\tau}\Big(\prod_{s=1}^{\tau}\lambda_{w_s}\Big)\,\delta_{\,q^++\mathrm{count}(w)} .$$
--   Then for every function $f$ on $\mathbb Z^n_{\ge 0}$ and every $k\ge0$,
--   $$\mathbb E\big[f(Q^{t_{k+1}})\big]=\mathbb E\Big[\int f(q')\,P\big(Q^{t_k},dq'\big)\Big].$$
--
--   That is, $(Q^{t_k})_{k\ge0}$ is a time-homogeneous Markov chain with kernel $P$. This links the pathwise description of the epoch queues, on which the all-times bound of App. D is stated, with the kernel description, on which the stationary bound (11) and the drift lemma (Lemma 4.2) are stated.
--
--   **Formalization Note** The left side is the finite-sum expectation `expect` over the first $(k+1)\tau$ arrivals; the right side integrates against `epochKernel`, a finite mixture of Dirac measures, inside the expectation over the first $k\tau$ arrivals. No assumption on $f$ is needed because all measures involved are finitely supported.
-- source:
--   Kerimov, Ashlagi, Gurvich, Dynamic Matching: Characterizing and Achieving Constant Regret, SSRN 3824407 (version of Apr 15, 2023), §4.3, p. 21: "Under the exhaustive resolving policy, the process (Q^{t_k}, k in N) is clearly a Markov chain. We let P_q{.} be the probability law of this Markov chain initialized at q"; App. D, p. 49.

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving
import Definitions.hex_dd.hex_8c.Def_ConstRegretMatch_Upper_EpochKernel

namespace ConstRegretMatch.Upper

open MeasureTheory ProbabilityTheory

/-- §4.3, p. 21: the epoch queues `(Q^{t_k}, k ∈ ℕ)` of the exhaustive resolving policy form a Markov
chain with transition kernel `epochKernel`: for every `f`, the expectation of `f(Q^{t_{k+1}})` equals
the expectation of `∫ f dP(Q^{t_k}, ·)`. -/
theorem epoch_chain_markov {n d : ℕ} (N : MatchingNetwork n d) (lam : Fin n → ℝ)
    (hlam : IsArrivalRates lam) (sel : (Fin n → ℕ) → Fin d → ℕ) (Qp : Finset (Fin n))
    (τ k : ℕ) (f : (Fin n → ℕ) → ℝ) :
    expect lam ((k + 1) * τ) (fun ω => f (epochQueue N sel Qp τ (k + 1) ω)) =
      expect lam (k * τ) (fun ω => ∫ q', f q' ∂(epochKernel N lam sel Qp τ
        (epochQueue N sel Qp τ k ω))) := by sorry

end ConstRegretMatch.Upper
