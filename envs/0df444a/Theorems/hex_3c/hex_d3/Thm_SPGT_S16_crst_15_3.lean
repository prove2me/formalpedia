-- Prove2me | Theorems.hex_3c.hex_d3.Thm_SPGT_S16_crst_15_3
-- name    : SPGT.S16.crst_15_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:50.167084+00:00
-- url     : https://prove2.me/theorems/3cd3e75f-d7b6-5c8d-b064-12ef18853494
-- title:
--   CRST 15.3: a path across a nearly induced cycle meets a $Y$-complete vertex
-- statement:
--   Let $G\in\mathcal F_6$ (a Berge graph in which $K_4$ appears neither in $G$ nor in $\overline G$, with no long prism in $G$ or $\overline G$ and no double diamond in $G$). Let $C$ be a cycle of $G$ of length $n\ge 6$ with vertices $p_1,\dots,p_n$ in order, and let $1<h<i$ and $i+1<j<n$. Suppose $C$ is induced except possibly for an edge $p_hp_j$. Let $Y\subseteq V(G)\setminus V(C)$ be nonempty and anticonnected, such that the only $Y$-complete vertices of $C$ are $p_n,p_1,p_i,p_{i+1}$. Suppose there is an induced path $F$ of $G\setminus Y$ from $p_h$ to $p_j$ (possibly of length one) whose interior is disjoint from $V(C)$ and has no neighbours in $V(C)\setminus\{p_h,p_j\}$. Then some vertex of $F$ is $Y$-complete.
--
--   This lemma is used repeatedly in the analysis of odd wheels (CRST 16.1 and 16.2) to rule out configurations in which a path leaves the rim of a wheel and returns to it.
--
--   **Formalization Note** The cycle is a list `cl` indexed from $0$, so $p_t$ is `cl[t-1]`; accordingly the indices $h,i,j$ of the Lean statement are the paper's $h-1,i-1,j-1$, and the $Y$-complete vertices of $C$ are those at positions $n-1,0,i,i+1$. Adjacency between vertices of $C$ is cyclic except for the pair at positions $h,j$, about which nothing is assumed. The disjointness of the interior of $F$ from $C$ is implied by the other hypotheses and is stated explicitly.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), Section 15, statement 15.3 (p. 163)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_15_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (cl : List V) (hn : 6 ≤ cl.length) (hnd : cl.Nodup) (h i j : ℕ) (h0h : 0 < h) (hhi : h < i)
    (hij : i + 1 < j) (hjn : j + 1 < cl.length)
    (hcyc : ∀ a b u w, cl[a]? = some u → cl[b]? = some w → ¬ (a = h ∧ b = j) →
      ¬ (a = j ∧ b = h) → (G.Adj u w ↔ ((a + 1) % cl.length = b ∨ (b + 1) % cl.length = a)))
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ v ∈ cl, v ∉ Y)
    (hYcomp : ∀ a u, cl[a]? = some u →
      (IsCompleteTo G u Y ↔ (a + 1 = cl.length ∨ a = 0 ∨ a = i ∨ a = i + 1)))
    (F : List V) (ph pj : V) (hph : cl[h]? = some ph) (hpj : cl[j]? = some pj)
    (hF : IsInducedPath G F) (hF0 : F.head? = some ph) (hF1 : F.getLast? = some pj)
    (hFY : ∀ x ∈ F, x ∉ Y)
    (hFint : ∀ x ∈ F, x ≠ ph → x ≠ pj →
      x ∉ cl ∧ ∀ a u, cl[a]? = some u → a ≠ h → a ≠ j → ¬ G.Adj x u) :
    ∃ x ∈ F, IsCompleteTo G x Y := by sorry

end SPGT.S16
