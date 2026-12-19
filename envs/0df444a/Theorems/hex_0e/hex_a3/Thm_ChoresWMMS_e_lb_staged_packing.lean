-- Prove2me | Theorems.hex_0e.hex_a3.Thm_ChoresWMMS_e_lb_staged_packing
-- name    : ChoresWMMS.e_lb_staged_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:42:22.736671+00:00
-- url     : https://prove2.me/theorems/0ea32430-c53b-59ff-ac33-52d14bcdde98
-- title:
--   Staged integral packing with nested allowed bins
-- statement:
--   This is the staged form of the greedy packing used by Nguyen, Elbassioni and Rothe (Lemma 5.5) to bound the WMMS values in their lower-bound family. In that construction, the chores of each block are packed only into the bins of agents in earlier (or the same) groups, stage by stage. This lemma packages the whole staged process into one statement.
--
--   Let $B$ be a set of bins with capacities $\mathrm{cap}(x)\ge0$, and $I$ a finite set of items with sizes $s_k>0$. Each item has a **level** $\mathrm{lev}(k)\in\{0,\dots,L_{\max}\}$. Items of level $\ell$ may only use the bins in $S_\ell\subseteq B$, where the allowed sets grow with the level ($S_\ell\subseteq S_{\ell'}$ for $\ell\le\ell'$), and every item of level $\ell$ has size at most $\eta_\ell$. If for every level $\ell\le L_{\max}$
--   $$
--   \sum_{k:\,\mathrm{lev}(k)\le\ell}s_k\ +\ |S_\ell|\,\eta_\ell\ \le\ \sum_{x\in S_\ell}\mathrm{cap}(x),
--   $$
--   then there is an integral assignment $f:I\to B$ with $f(k)\in S_{\mathrm{lev}(k)}$ for every item and
--   $$
--   \sum_{k:\,f(k)=x}s_k\le\mathrm{cap}(x)\qquad\text{for every bin }x.
--   $$
--
--   The proof processes the levels in increasing order and applies the batch-packing lemma `ChoresWMMS.e_lb_batch_packing` at each level. The term $|S_\ell|\,\eta_\ell$ is the integrality reserve.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.2, proof of Lemma 5.5 (staged greedy packing using Lemma 5.4), p. 13.

import Mathlib

namespace ChoresWMMS

open Finset

theorem e_lb_staged_packing {B I : Type} [DecidableEq B] [Fintype I] [DecidableEq I] (cap : B → ℝ)
    (hcap : ∀ x, 0 ≤ cap x) (lev : I → ℕ) (Lmax : ℕ) (hlev : ∀ k, lev k ≤ Lmax)
    (S : ℕ → Finset B) (hS : Monotone S) (s : I → ℝ) (hs : ∀ k, 0 < s k) (η : ℕ → ℝ)
    (hη : ∀ k, s k ≤ η (lev k))
    (hcond : ∀ ℓ ≤ Lmax, ∑ k ∈ univ.filter (fun k => lev k ≤ ℓ), s k + (S ℓ).card * η ℓ ≤
      ∑ x ∈ S ℓ, cap x) :
    ∃ f : I → B, (∀ k, f k ∈ S (lev k)) ∧
      ∀ x, ∑ k ∈ univ.filter (fun k => f k = x), s k ≤ cap x := by sorry

end ChoresWMMS
