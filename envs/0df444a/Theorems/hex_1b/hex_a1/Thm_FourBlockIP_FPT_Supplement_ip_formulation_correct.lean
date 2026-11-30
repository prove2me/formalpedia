-- Prove2me | Theorems.hex_1b.hex_a1.Thm_FourBlockIP_FPT_Supplement_ip_formulation_correct
-- name    : FourBlockIP.FPT.Supplement.ip_formulation_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:56:36.818175+00:00
-- url     : https://prove2.me/theorems/1ba148ac-9a2b-5d96-8995-8eec1380b6f9
-- title:
--   The integer program (15)–(17) is feasible iff an $\ell$-fair size-constrained matching exists (Koutecký–Lassota–Ligthart, proof of Theorem 13)
-- statement:
--   Let $G=(U\,\dot\cup\,V,E)$ be a bipartite graph with $|V|=k$, let $\operatorname{col}:U\to\mathcal C$ be a colouring, let $\ell\in\mathbb Z_{\ge0}$ and $q^-,q^+\in\mathbb Z$. For a colour $c$ and a set $T\subseteq V$ let $N_{c,T}$ be the number of vertices $u\in U$ with $\operatorname{col}(u)=c$ and neighbourhood $N_G(u)=T$.
--
--   Consider the integer program in the variables $a_{c,T,v}$, $L_v$, $\alpha_v$, $\sigma_{c,v}$ (sums over $T$ range over subsets of $V$):
--
--   $$\sum_{c\in\mathcal C}\sum_{T\ni v}a_{c,T,v}-L_v=0\quad(v\in V),\tag{15}$$
--
--   $$\sum_{v\in T}a_{c,T,v}=N_{c,T}\quad(c\in\mathcal C,\ T\subseteq V),\tag{16}$$
--
--   $$\sum_{T\ni v}a_{c,T,v}-\alpha_v-\sigma_{c,v}=0\quad(c\in\mathcal C,\ v\in V),\tag{17}$$
--
--   with the bounds $0\le\alpha_v\le|U|$, $q^-\le L_v\le q^+$, $0\le a_{c,T,v}\le N_{c,T}$ and $0\le\sigma_{c,v}\le\ell$.
--
--   Then this integer program has an integral solution if and only if there is a left-perfect many-to-one matching $M$ (every $u\in U$ matched along an edge to exactly one $v\in V$) that is $\ell$-fair,
--
--   $$\max_{c\in\mathcal C}|M(v)_c|-\min_{c\in\mathcal C}|M(v)_c|\le\ell\quad\text{for all }v\in V,$$
--
--   and satisfies the size constraints $q^-\le|M(v)|\le q^+$ for all $v\in V$.
--
--   This is the correctness of the natural 4-block formulation of Max-Min Fair Matching with size constraints, with one block per colour, global variables $(\alpha_v,L_v)_v$ and global constraints (15); combined with Theorem 2 it yields the FPT algorithm of Theorem 13.
--
--   **Formalization Note** The instance is the published structure `FairMatchingInstance` ($U=\mathrm{Fin}\,|U|$, $V=\mathrm{Fin}\,k$, $\mathcal C=\mathrm{Fin}\,|\mathcal C|$, adjacency as a Boolean predicate), and the right-hand side is its predicate `IsYes`. The variables $a_{c,T,v}$ are indexed by all triples; those with $v\notin T$ occur in no constraint other than their bounds, exactly as if they were absent. The source first normalizes $q^\pm$ and $\ell$ to $[0,|U|]$; the equivalence holds without that normalization.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), Appendix B, pp. 20–21: IP (15)–(17) with its variable bounds, and the proof of Theorem 13: 'We show that it is feasible if and only if there is an ℓ-fair matching M with q⁻ ≤ |M(v)| ≤ q⁺ for all v ∈ V.'

import Mathlib
import Definitions.hex_fa.hex_ac.Def_FourBlockIP_FPT_Supplement_FairMatching

namespace FourBlockIP.FPT.Supplement

open Finset

theorem ip_formulation_correct (I : FairMatchingInstance) :
    (∃ (a : Fin I.nC → Finset (Fin I.k) → Fin I.k → ℤ) (L α : Fin I.k → ℤ)
        (σ : Fin I.nC → Fin I.k → ℤ),
      (∀ v, ∑ c, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - L v = 0) ∧
      (∀ c T, ∑ v ∈ T, a c T v =
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - α v - σ c v = 0) ∧
      (∀ v, 0 ≤ α v ∧ α v ≤ (I.nU : ℤ)) ∧
      (∀ v, I.qMinus ≤ L v ∧ L v ≤ I.qPlus) ∧
      (∀ c T v, 0 ≤ a c T v ∧ a c T v ≤
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, 0 ≤ σ c v ∧ σ c v ≤ (I.ell : ℤ))) ↔ I.IsYes := by sorry

end FourBlockIP.FPT.Supplement
