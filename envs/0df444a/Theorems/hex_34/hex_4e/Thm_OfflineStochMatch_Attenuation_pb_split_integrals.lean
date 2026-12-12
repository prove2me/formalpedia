-- Prove2me | Theorems.hex_34.hex_4e.Thm_OfflineStochMatch_Attenuation_pb_split_integrals
-- name    : OfflineStochMatch.Attenuation.pb_split_integrals
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T14:10:33.230425+00:00
-- url     : https://prove2.me/theorems/344eff28-83b0-509a-81cc-ad2ca0de23de
-- title:
--   Two integrated inequalities for thinned Poisson-binomial tails
-- statement:
--   Let $p_1,\ldots,p_m\in[0,b]$ with $0<b\le 1$ and let $k\ge 2$ be an integer. For $x\in[0,1]$ take independent Bernoulli random variables of parameters $xp_i$ and write $N_x$ for their sum. Put
--   $$ A(x)=\Pr(N_x\le k),\qquad B(x)=\Pr(N_x=k),\qquad C(x)=\Pr(N_x=k-1).$$
--   Then
--   $$\int_0^1 x(A(x)-2B(x))\,dx\ge0.$$
--   If $\sum_i p_i\le k-b/2$, then for all $z,f\ge0$,
--   $$\int_0^1 x\left[z^2(1-x)A(x)+zf(1-2x)B(x)+f^2 x(C(x)-B(x))\right]dx\ge0.$$
--
--   **Formalization Note** The fold computes $g(n,x)=\Pr(N_x<n)$ by conditioning on the first Bernoulli variable. Thus $A=g(k+1,x)$, $B=A-g(k,x)$ and $C=g(k,x)-g(k-1,x)$.
-- source:
--   New auxiliary result for Brubach et al., https://arxiv.org/pdf/2106.06892v3, Theorem 1, Eq. (7) on p. 10 and the one-sided probability on p. 11. Used for bisection of the edge having the largest conditional probability of a failed probe in side_int_own (696750c1-159b-5778-a51b-87dbffc652f2).

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem pb_split_integrals (l : List ℝ) (b : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hb : 0 < b) (hb' : b ≤ 1) (hl : ∀ p ∈ l, 0 ≤ p ∧ p ≤ b)
    (z f : ℝ) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    let g := l.foldr (fun (p : ℝ) g (n : ℕ) (x : ℝ) => (1-x*p)*g n x + x*p*g (n-1) x)
      (fun (n : ℕ) (_ : ℝ) => if 0 < n then (1 : ℝ) else 0)
    0 ≤ (∫ x in (0:ℝ)..1, x*(2*g k x - g (k+1) x)) ∧
      (l.sum ≤ k - b/2 → 0 ≤ ∫ x in (0:ℝ)..1,
        x*(z^2*(1-x)*g (k+1) x + z*f*(1-2*x)*(g (k+1) x-g k x) +
          f^2*x*((g k x-g (k-1) x)-(g (k+1) x-g k x)))) := by sorry

end OfflineStochMatch.Attenuation
