-- Prove2me | Theorems.hex_31.hex_ad.Thm_NetPriceDisc_Random_netp_word_ineq
-- name    : NetPriceDisc.Random.netp_word_ineq
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T17:18:54.636937+00:00
-- url     : https://prove2.me/theorems/31adc04e-b271-50bb-86e8-e49ed140e103
-- title:
--   Per-word arc-coincidence inequality for walks in a directed Erdos-Renyi network
-- statement:
--   Let $n,k\ge 0$, $q\in[0,1]$ and $w\in\{f,b\}^k$ (Bool-valued, `true` = backward step). For a vertex sequence $v=(v_0,\dots,v_k)\in[n]^{k+1}$ with no consecutive repeats ($v_{t-1}\ne v_t$), let $d_w(v)$ be the number of distinct arcs among $a_t=(v_{t-1},v_t)$ if $w_t=f$ and $a_t=(v_t,v_{t-1})$ if $w_t=b$ ($t=1..k$). Then $\sum_{v} q^{d_f(v)}\le \sum_{v} q^{d_w(v)}$ with $f=(f,\dots,f)$; sums over all non-repeating $v$. (Equivalently: for every $D$, $\#\{v:d_w(v)\le D\}\ge\#\{v:d_f(v)\le D\}$, verified by brute force for $n\le5,k\le5$.) Probabilistically: for the directed Erdos-Renyi graph $G(n,q)$, $\mathbb E[\mathbf 1^T A_1\cdots A_k\mathbf 1]\ge\mathbb E[\mathbf 1^TG^k\mathbf 1]$ whenever each $A_t\in\{G,G^T\}$.
-- source:
--   child lemma of NetPriceDisc.Random.lemma_5_5_i (expansion of walks of G+G^T over words in {G,G^T}; p. 19 of the paper)

import Mathlib

theorem NetPriceDisc.Random.netp_word_ineq (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (w : Fin k → Bool) :
    ∑ v : Fin (k + 1) → Fin n,
      (if ∀ t : Fin k, v t.castSucc ≠ v t.succ then
        q ^ (Finset.univ.image (fun t : Fin k => (v t.castSucc, v t.succ))).card else 0)
    ≤ ∑ v : Fin (k + 1) → Fin n,
      (if ∀ t : Fin k, v t.castSucc ≠ v t.succ then
        q ^ (Finset.univ.image (fun t : Fin k =>
          if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0) := by sorry
