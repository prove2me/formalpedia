-- Prove2me | Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
-- name    : ChenCapacityTerminals.Exact.redirect_restriction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:51:41.002708+00:00
-- url     : https://prove2.me/theorems/0a63baf5-b97b-502d-a378-8b2605259cde
-- title:
--   Restriction by head filtering and tail redirection preserves region cuts
-- statement:
--   This is the child construction used in the proof of Theorem 3.2 (conditioned terminal batching).
--
--   Let $G=(V,A)$ be a valid directed network with nonnegative capacities, let $r$ be a label and let $C\subseteq\mathbb N$ be a region with $r\notin C$. The *restriction of $G$ to $C$ with root $r$* is the network $G_C$ with vertex set $C\cup\{r\}$ obtained by scanning the arcs of $G$ once: an arc $(u,v)$ is retained exactly when its head $v$ lies in $C$, and its tail is replaced by $r$ when $u\notin C$. No arcs are merged. Then:
--
--   1. cuts of subsets of the region are preserved: for every $X\subseteq C$,
--   $$\mathrm{cut}_{G_C}(X)=\mathrm{cut}_G(X),$$
--   where $\mathrm{cut}_H(X)$ is the total capacity of arcs entering $X$ from the rest of $H$;
--   2. indegrees do not grow: $\deg^-_{G_C}(v)\le\deg^-_G(v)$ for every $v\in C$;
--   3. if $1+\deg^-_G(v)\le b(v)$ for every $v\in C$, then the restriction has size
--   $$|V(G_C)|+|A(G_C)|\le 1+\sum_{v\in C} b(v).$$
--
--   Together with the mass bound of Lemma 3.1 this gives the paper's estimate that a current region with $j$ surviving terminals has size at most $1+(U/\eta)j$, and it shows that the recursion may restrict without coalescing parallel arcs.
--
--   **Formalization Note** The restricted network is written inline as `⟨insert r C, (G.arcs.filter (head ∈ C)).map (redirect tails)⟩`; `mass b C` is $\sum_{v\in C} b(v)$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'When constructing a child, scan its parent once, retain arcs with heads in the child, and redirect external tails to its root' and 'A current region with j surviving labels has size at most 1 + (U/η)j'

import Definitions.hex_8a.hex_2c.Def_ChenCapacityTerminals_Exact_Network

set_option autoImplicit false
open ChenCapacityTerminals.Exact

theorem ChenCapacityTerminals.Exact.redirect_restriction (G : Network) (r : ℕ) (C : Finset ℕ) (b : ℕ → ℕ) (hG : G.Valid) (hr : r ∉ C) :
    (∀ X ⊆ C, cut ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ X = cut G X) ∧
    (∀ v ∈ C, indegree ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ v ≤ indegree G v) ∧
    ((∀ v ∈ C, 1 + indegree G v ≤ b v) →
      (⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ : Network).size ≤
        1 + mass b C) := by sorry
