-- Prove2me | Theorems.hex_2a.hex_b3.Thm_PerishableInventory_reverse_charge_bound
-- name    : PerishableInventory.reverse_charge_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:26.69715+00:00
-- url     : https://prove2.me/theorems/2ab3bd29-841b-50e7-8851-f0106b380e4a
-- title:
--   Eq. (6): the expiry of a capped stationary policy is at least the reversed store's expiry in excess of the shortfall below a fixed level
-- statement:
--   Let daily demands be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$, let $h>0$ and $p>0$, and let $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ be the newsvendor target. Consider a stationary admissible policy whose available stock satisfies $0\le Y_t\le z^*$ in every period, and let $V$ be its expected expiry per period. For $0\le s\le z^*$, let $N$ be the first $n\ge1$ with $D_{n-1}\ge z^*$, so that dates $0,\dots,N-1$ form the clearing cycle that starts on date $0$, and let $R(s)$ be the expiry on date $0$ of a second store that starts empty, orders up to $s$ every period, and serves $D_{N-1},\dots,D_1,D_0$ in this order. Then:
--
--   1. $$V\ \ge\ \mathbb E\Big[\big(R(s)-(s-Y_0)^+\big)^+\Big].$$
--   2. $R(s)$ is independent of $Y_0$.
--   3. $R(s)$ has the stationary distribution of one period's expiry at base stock $s$: if a store facing i.i.d. demands with law $\mu$ starts empty and orders up to $s$ every period, the probability that its expiry $E_t$ in period $t$ lies in a Borel set $B$ tends to $\mathbb P(R(s)\in B)$ as $t\to\infty$.
--
--   This is inequality (B.2) of the source paper, stated after Lemma B.1 and proved in Online Appendix B.1, where $R(s)$ is a random variable with the stationary distribution of one period's expiry at base stock $s$ that is independent of $Y_0$; claims 2 and 3 show that the $R(s)$ above is such a variable. Each unit by which the stock falls short of $s$ can avoid at most one unit of the reversed store's expiry, so the policy's expiry is at least the excess of that expiry over the shortfall. The paper uses the inequality to decide when the newsvendor target is exactly optimal (Theorem 3) and to bound the extra cost of a fixed target (Proposition 4).
--
--   **Formalization Note** A stationary admissible policy is `StationaryPolicy μ m` from `perishable_inventory_stationary`: periods $t\in\mathbb Z$, demands with law $\mu$ that are independent of the past, stock-by-age and target processes adapted to the filtration that follow the FIFO dynamics, and a joint law that is invariant under time shifts. $Y_0$ is `π.stock 0` and $V$ is `π.meanExpiry`; the bound $0\le Y_t\le z^*$ is assumed in every period and at every sample point. $R(s)$ is realized on the policy's own demands as `reversedFirstExpiry` over the cycle length `clearingLength (fun k => π.D k ω) (nvTarget μ h p) 0`, both from `perishable_inventory_marks`; if no demand reaches $z^*$, an event of probability zero, then $N=0$ and $R(s)=0$. Claim 2 is `IndepFun` under the policy's probability measure. In claim 3, the store that orders up to $s$ runs on an arbitrary demand environment `S` for $\mu$, $E_t$ is `expiry m (fun k => S.D k ω) (fun _ => s) t`, and the convergence holds for every measurable set $B$. Since the expectation in claim 1 depends only on the joint law of $R(s)$ and $Y_0$, claims 1 to 3 give the paper's inequality for every such $R(s)$. The expectations in claim 1 are Bochner integrals of bounded functions, and $h$ and $p$ enter only through $z^*$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix B.1, inequality (B.2), stated after Lemma B.1 (Expiry at and Above a Fixed Level), p. ec6; proof in the last paragraph of the proof of Lemma B.1 and inequality (B.2), pp. ec8-ec9.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem reverse_charge_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ) (hh : 0 < h) (hp : 0 < p)
    (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (s : ℝ) (hs : 0 ≤ s) (hsz : s ≤ nvTarget μ h p) :
    ∫ ω, max 0 (reversedFirstExpiry m (clearingLength (fun k : ℕ => π.D k ω) (nvTarget μ h p) 0)
        (fun k : ℕ => π.D k ω) s - max 0 (s - π.stock 0 ω)) ∂π.P ≤ π.meanExpiry ∧
    IndepFun (fun ω => reversedFirstExpiry m
        (clearingLength (fun k : ℕ => π.D k ω) (nvTarget μ h p) 0) (fun k : ℕ => π.D k ω) s)
      (π.stock 0) π.P ∧
    ∀ (S : DemandEnv μ) (B : Set ℝ), MeasurableSet B →
      Tendsto (fun t : ℕ => S.P {ω | expiry m (fun k => S.D k ω) (fun _ => s) t ∈ B}) atTop
        (𝓝 (π.P {ω | reversedFirstExpiry m
          (clearingLength (fun k : ℕ => π.D k ω) (nvTarget μ h p) 0) (fun k : ℕ => π.D k ω) s ∈ B})) := by
  sorry

end PerishableInventory
