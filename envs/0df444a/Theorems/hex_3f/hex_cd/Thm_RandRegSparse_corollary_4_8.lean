-- Prove2me | Theorems.hex_3f.hex_cd.Thm_RandRegSparse_corollary_4_8
-- name    : RandRegSparse.corollary_4_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:45:12.427299+00:00
-- url     : https://prove2.me/theorems/3fcd3441-e1f2-5c65-8fe9-909299928de1
-- title:
--   Corollary 4.8 — matching loss of Erdős–Rényi graphs with constant average degree
-- statement:
--   Fix $p\in(0,1)$, $q=1-p$, a constant $d>0$, and suppose $D\sim\mathcal D_p$. For the Erdős–Rényi graph $\mathrm{ER}_n$ with edge probability $d/n$, independent of $D$,
--   $$\frac{L(\mathrm{ER}_n,D)}{np}\xrightarrow{P}F_\lambda(t^*),$$
--   that is, for all $\eta,\theta>0$, eventually $P\{|L(\mathrm{ER}_n,D)/(np)-F_\lambda(t^*)|>\eta\}\le\theta$. Here $F_\lambda(t^*)=(\lambda t^*+1)\exp(-\lambda t^*)+t^*-1$, $\lambda=(1-q)d$, and $t^*\in(0,1)$ is the smallest fixed point of $t=\exp(-\lambda\exp(-\lambda t))$. Moreover, $F_\lambda(t^*)=\exp(-(1-q)d)(1+o_d(1))$ for large $d$, that is, the ratio tends to $1$ as $d\to\infty$.
--
--   Differences from the source:
--   - reading: Erdős–Rényi graph with constant average degree d → edge probability d/n with a real constant d > 0; reason: the paper's convention (p. 28)
--   - encoding: convergence in probability; o_d(1) → ε–N statement under the joint law of (ER_n, D); ratio limit as the real d′ → ∞; reason: definitions
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Corollary 4.8, p. 21

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport
import Definitions.hex_34.hex_45.Def_RandRegSparse_ErdosRenyi

namespace RandRegSparse

open Filter Topology

/-- **Corollary 4.8** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Corollary 4.8, p. 21). Suppose `D ∼ D_p`. For the Erdős–Rényi graph
`ER_n` with constant average degree `d`, `L(ER_n, D)/(np) → F_λ(t*)` in probability, where
`F_λ(t*) = (λt* + 1) exp(−λt*) + t* − 1`, `λ = (1 − q)d`, `t* ∈ (0, 1)` is the smallest fixed point
of `t = exp(−λ exp(−λt))`, and `F_λ(t*) = exp(−(1 − q)d)(1 + o_d(1))` for large `d`.

**Formalization Note.** `ER_n` has edge probability `d/n` (the paper's convention, p. 28), with
`d > 0` real; `(G, D)` are independent (`erJointProb`) and `L(G, D) = matchLoss G (supp D)`.
Convergence in probability is `∀ η, θ > 0, ∃ N, ∀ n ≥ N, P{|L/(np) − F_λ(t*)| > η} ≤ θ`. The
`o_d(1)` clause is `F_{λ(d')}(t*(λ(d')))/exp(−(1 − q)d') → 1` as the real `d' → ∞`. -/
theorem corollary_4_8 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℝ) (hd : 0 < d) :
    (∀ η : ℝ, 0 < η → ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      erJointProb n d p (fun G S =>
        η < |matchLoss G S / (n * p) - FLam ((1 - (1 - p)) * d) (tStar ((1 - (1 - p)) * d))|) ≤ θ) ∧
    Tendsto (fun d' : ℝ => FLam ((1 - (1 - p)) * d') (tStar ((1 - (1 - p)) * d')) /
        Real.exp (-((1 - (1 - p)) * d'))) atTop (𝓝 1) := by sorry

end RandRegSparse
