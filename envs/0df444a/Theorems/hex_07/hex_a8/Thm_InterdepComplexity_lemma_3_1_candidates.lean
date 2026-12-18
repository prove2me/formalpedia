-- Prove2me | Theorems.hex_07.hex_a8.Thm_InterdepComplexity_lemma_3_1_candidates
-- name    : InterdepComplexity.lemma_3_1_candidates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:42:57.871382+00:00
-- url     : https://prove2.me/theorems/07a853c5-b95f-5076-90fb-ef1f3af944b4
-- title:
--   Lemma 3.1 (proof): $R^*_D$ is attained and equals some $1/\rho_i(s)$
-- statement:
--   This is the observation behind the binary search of Lemma 3.1.
--
--   Let $n\ge1$ agents and $k\ge1$ signals be given, together with arbitrary real parameters $\rho_i(s)$ ($i\in[n]$, $s\in[k]^n$) and arbitrary relations $\sigma=(\sigma_i(s_{-i}))_{i,s_{-i}}$ on $[k]$. Then the optimal deterministic ratio
--
--   $$
--   R^*_D(\rho,\sigma)=\min_{x\in TD(\sigma)} R(\rho,x)
--   $$
--
--   is attained by some deterministic truthful rule $x\in TD(\sigma)$, and its value is one of the at most $nk^n$ numbers $1/\rho_i(s)$:
--
--   $$
--   R^*_D(\rho,\sigma)=\frac{1}{\rho_i(s)}\quad\text{for some } i\in[n],\ s\in[k]^n .
--   $$
--
--   The second statement is what limits the binary search of Lemma 3.1 to $O(\log N)$ candidate values of $\gamma$. The first states that the minimum in the definition of $R^*_D$ exists, so an optimal deterministic mechanism exists.
--
--   **Formalization Note.** `optD ρ σ` is the infimum of `ratioD ρ x` over `detTruthful σ`. The constant rule that always selects agent $0$ lies in $TD(\sigma)$ for every $\sigma$, so this set is nonempty. Every deterministic rule has ratio $\max_s 1/\rho_{i(s)}(s)$, so the set of attained ratios is finite. No positivity of $\rho$ is needed.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 3.1 and its proof, p. 8 (PDF 9): "Because R*_D(v) must be equal to 1/rho_i(s) for some i in [n] and s in [k]^n, there are at most n k^n possible values"

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

namespace InterdepComplexity

theorem lemma_3_1_candidates {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) :
    ∃ x ∈ detTruthful σ, ratioD ρ x = optD ρ σ ∧ ∃ i s, optD ρ σ = 1 / ρ i s := by sorry

end InterdepComplexity
