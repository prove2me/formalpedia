-- Prove2me | Theorems.hex_19.hex_f6.Thm_FourBlockIP_Prop10_aggregated_bounds
-- name    : FourBlockIP.Prop10.aggregated_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:28.022376+00:00
-- url     : https://prove2.me/theorems/19f645f4-deb7-557f-bcda-14ba13a35c0d
-- title:
--   Admissible bounds for the aggregated variables and the radius bound (Koutecký–Lassota–Ligthart, proof of Proposition 10)
-- statement:
--   Consider a 4-block integer program with global variables $x_0\in\mathbb Z^p$, local variables $\hat x=(x_1,\dots,x_n)\in\mathbb Z^{tn}$, linking blocks $B=[B_1,\dots,B_n]\in\mathbb Z^{r\times tn}$ and bounds $l\le x\le u$, written $l=(l_0,\hat l)$ and $u=(u_0,\hat u)$. Let $k_1,\dots,k_\ell\in\mathbb Z$. For a global row $i\in[r]$ and an index $c\in[\ell]$ let $S_{ic}=\{j\in[tn]: B_{ij}=k_c\}$ be the set of local variables carrying coefficient $k_c$ in row $i$, and let $z_{ic}=\sum_{j\in S_{ic}}\hat x_j$ be the aggregated variable of the proof of Proposition 10. If $x$ is feasible, then
--
--   $$\sum_{j\in S_{ic}}\hat l_j\ \le\ z_{ic}\ \le\ \sum_{j\in S_{ic}}\hat u_j .$$
--
--   Moreover, the radius of the box of the global variables $y=(x_0,z)$ is controlled by
--
--   $$\sum_{j\in[tn]}|\hat u_j-\hat l_j|\le tn\,\|u-l\|_\infty,\qquad \max\Big\{\|u_0-l_0\|_\infty,\ \sum_{j\in[tn]}|\hat u_j-\hat l_j|\Big\}\le(1+tn)\,\|u-l\|_\infty .$$
--
--   The first two inequalities show that adding the bounds on $z$ to the side constraints $Vy\le w$ of the framework (Lemma 7) does not cut off any feasible solution. The last inequality bounds the radius $\rho$ of the region of global variables, so that $\log\rho=O(\log(tn)+\log\|u-l\|_\infty)$ in the running time of Proposition 10.
--
--   **Formalization Note** The instance is the platform's `FourBlockIP.FPT.Instance`; local variables are indexed by pairs $(i,j)\in[n]\times[t]$, and $\|u-l\|_\infty$ is `domainLength I.l I.u` (zero when there are no variables). The bounds hold for any list $k$; the distinctness of the $k_c$ is not needed.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 17, proof of Proposition 10: 'For (i,l) ∈ [r]×[ℓ], we may bound the variable z_il through Σ_{j∈[tn]: B_ij = k_l} l_j ≤ z_il ≤ Σ_{j∈[tn]: B_ij = k_l} u_j. ... ρ ≤ max{‖u_0 − l_0‖∞, Σ_{j∈[tn]} |u_j − l_j|} ≤ (1 + tn)‖u − l‖∞.'

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data

namespace FourBlockIP.Prop10

open FourBlockIP.FPT

theorem aggregated_bounds (I : Instance) {ℓ : ℕ} (k : Fin ℓ → ℤ) (x : Var I → ℤ)
    (hx : Feasible I x) (a : Fin I.r) (c : Fin ℓ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), I.l (.inr ij)) ≤
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), x (.inr ij) ∧
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), x (.inr ij)) ≤
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), I.u (.inr ij) ∧
      (∑ ij : Fin I.n × Fin I.t, |I.u (.inr ij) - I.l (.inr ij)|) ≤
        ((I.t * I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) ∧
      max (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℤ)
          (∑ ij : Fin I.n × Fin I.t, |I.u (.inr ij) - I.l (.inr ij)|) ≤
        ((1 + I.t * I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) := by sorry

end FourBlockIP.Prop10
