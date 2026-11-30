-- Prove2me | Theorems.hex_0d.hex_dd.Thm_SPGT_S58_lemma_6_1_os_K4
-- name    : SPGT.S58.lemma_6_1_os_K4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:37:54.63921+00:00
-- url     : https://prove2.me/theorems/0ddda4e0-aad2-5bf3-9768-27e112ba00a6
-- title:
--   CRST 6.1 claim (12), $K_4$ case: overshadowed appearance of $K_4$ in $\overline G$
-- statement:
--   Let $G$ be a graph with complement $\overline G$, and let $Q=q_1\cdots q_m$ be an antipath of $G$ (an induced path of $\overline G$) with $m\ge 3$ vertices, $m$ odd. Call a vertex outside $Q$ of type $X_1$ if it is adjacent in $G$ to $q_2,\dots,q_m$ but not to $q_1$, of type $X_2$ if it is adjacent to $q_1,\dots,q_{m-1}$ but not to $q_m$, and of type $X$ if it is adjacent to every vertex of $Q$.
--
--   Suppose $e_1,d_2$ have type $X_1$, $e_2,d_1$ have type $X_2$, and $f_1,f_2,e_3$ have type $X$. Among these seven vertices, the edges of $G$ include
--
--   $$e_1d_1,\ e_1e_2,\ e_1f_1,\ e_1e_3,\ f_2d_2,\ f_2e_2,\ f_2f_1,\ d_2d_1,\ d_2e_2,\ d_1f_1,\ e_2e_3,$$
--
--   and the pairs
--
--   $$e_1d_2,\ e_1f_2,\ d_2f_1,\ d_2e_3,\ e_2d_1,\ e_2f_1,\ d_1f_2,\ d_1e_3,\ f_1e_3,\ f_2e_3$$
--
--   are non-edges, with $e_1\ne d_2$, $e_2\ne d_1$, $f_1\ne e_3$, $f_2\ne e_3$. Let $g$ be a further vertex, distinct from and nonadjacent in $G$ to each of $e_1,d_2,e_2,d_1$. Then for every graph $J$ isomorphic to $K_4$ there is an **overshadowed appearance of $J$ in $\overline G$**.
--
--   This is the configuration reached in claim (12) of the proof of 6.1 when $H$ is a subdivision of $K_4$. In the notation of $H$: $e_i=bb_i$, $f_i=b_ib_3$, $d_1,d_2$ are the two edges of the branch $b_1$-$v$-$b_2$, and $g$ is the edge of the even branch $B_3$ at $b_3$. In $\overline G$ these vertices together with $Q$ form the line graph of a subdivision of $K_4$ in which $Q$ is an odd branch of length at least $3$, and $g$ overshadows it. The conclusion is the second outcome of 6.1.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 6, proof of 6.1, claim (12), p. 91

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_os_K4 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : IsK4Graph J)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ3 : 3 ≤ Q.length) (hodd : Odd Q.length)
    (e₁ d₂ e₂ d₁ f₁ f₂ e₃ g : V)
    (hX₁ : ∀ x ∈ [e₁, d₂], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y)
    (hX₂ : ∀ x ∈ [e₂, d₁], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y)
    (hX : ∀ x ∈ [f₁, f₂, e₃], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y)
    (hne : e₁ ≠ d₂ ∧ e₂ ≠ d₁ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃)
    (hadj : G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
      G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃)
    (hnon : ¬ G.Adj e₁ d₂ ∧ ¬ G.Adj e₁ f₂ ∧ ¬ G.Adj d₂ f₁ ∧ ¬ G.Adj d₂ e₃ ∧ ¬ G.Adj e₂ d₁ ∧
      ¬ G.Adj e₂ f₁ ∧ ¬ G.Adj d₁ f₂ ∧ ¬ G.Adj d₁ e₃ ∧ ¬ G.Adj f₁ e₃ ∧ ¬ G.Adj f₂ e₃)
    (hg : ∀ x ∈ [e₁, d₂, e₂, d₁], g ≠ x ∧ ¬ G.Adj g x) :
    ∃ R' : W → W → List V, IsAppearance J Gᶜ R' ∧ IsOvershadowed J Gᶜ R' := by sorry

end SPGT.S58
