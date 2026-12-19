-- Prove2me | Theorems.hex_1e.hex_8a.Thm_NetPriceDisc_Random_netp_lowimage
-- name    : NetPriceDisc.Random.netp_lowimage
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:57:43.343872+00:00
-- url     : https://prove2.me/theorems/1e8aaecf-b24e-5703-9095-793578463cd9
-- title:
--   Weighted count of walks visiting at most k-1 distinct vertices (directed Erdos-Renyi walk expansion)
-- statement:
--   Let $1\le k<n$, $q\in[\tfrac1{n-k+1},1]$ and $w\in\{f,b\}^k$ (Bool-valued, `true` = backward step). For $v\in[n]^{k+1}$ with no consecutive repeats, let $d_w(v)$ be the number of distinct arcs among $a_t=(v_{t-1},v_t)$ if $w_t=f$ and $a_t=(v_t,v_{t-1})$ if $w_t=b$, $t=1..k$. Then $\sum_{v:\ |\{v_0,\dots,v_k\}|\le k-1} q^{d_w(v)}\le (k-1)^k\,n^{\underline{k-1}}\,q^{k-2}$, the sum over non-repeating $v$. (Proof idea: $d_w(v)\ge |\mathrm{im}\,v|-1$ by connectivity; the number of $v$ with image of size $j$ is at most $P_j\,n^{\underline j}$ with $\sum_{j\le k-1}P_j\le (k-1)^k$; and $n^{\underline j}q^{j-1}\le n^{\underline{k-1}}q^{k-2}$ for $j\le k-1$ because $q\ge 1/(n-k+1)$.)
-- source:
--   child lemma of NetPriceDisc.Random.lemma_5_5_ii (p. 19, bound on E[1^T(G+G^T)^k 1]-2^k E[1^T G^k 1])

import Mathlib

theorem NetPriceDisc.Random.netp_lowimage (n k : ℕ) (q : ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hq0 : 1 / ((n : ℝ) - k + 1) ≤ q) (hq1 : q ≤ 1) (w : Fin k → Bool) :
    ∑ v : Fin (k + 1) → Fin n,
      (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card + 1 ≤ k then
        q ^ (Finset.univ.image (fun t : Fin k =>
          if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0)
    ≤ ((k : ℝ) - 1) ^ k * (n.descFactorial (k - 1) : ℝ) * q ^ ((k : ℤ) - 2) := by sorry
