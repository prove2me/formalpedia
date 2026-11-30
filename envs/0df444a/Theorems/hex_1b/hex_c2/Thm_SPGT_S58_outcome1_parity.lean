-- Prove2me | Theorems.hex_1b.hex_c2.Thm_SPGT_S58_outcome1_parity
-- name    : SPGT.S58.outcome1_parity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:08:33.528424+00:00
-- url     : https://prove2.me/theorems/1bc26939-3f4e-5615-ba05-d20809d00c51
-- title:
--   Parity of the new branch in outcome 5.8.1
-- statement:
--   Let $J$ be a 3-connected graph and $L(H)$ an appearance of $J$ in a graph $G$; for a vertex $c$ of $H$ write $\delta_H(c)$ for the set of edges of $H$ at $c$, viewed as a clique of $L(H)$. Let $P$ be an induced path of $G$ disjoint from $V(L(H))$, with ends $p_1,p_2$ (possibly equal). Suppose there are vertices $c_1,c_2$ of $H$, not in a common branch of $H$, such that $p_i$ is complete to $\delta_H(c_i)$ for $i=1,2$, and there are no other edges between $V(P)$ and $V(L(H))$ (outcome 5.8.1 of CRST 5.8). Assume moreover that $G$ is Berge.
--
--   Then the path $P$ has the right parity to extend the bipartition of $H$. More precisely, let $\mathrm{col}$ be a proper 2-colouring of the vertices of $H$, given by $\mathrm{col}:V(J)\to\mathbb Z/2$ on the branch vertices with $\mathrm{col}(u)+\mathrm{col}(v)\equiv|E(B_{uv})|$ and extended along each branch. Then
--   $$\mathrm{col}(c_1)+\mathrm{col}(c_2)\equiv |V(P)| \pmod 2.$$
--
--   Equivalently, the graph $H'$ obtained from $H$ by adding a path from $c_1$ to $c_2$ with $|V(P)|$ edges is bipartite. The reason is that $P$ together with the line graph of a suitable path of $H$ from $c_1$ to $c_2$ forms a hole of $G$, which must be even.
--
--   **Formalization Note** The colour of the internal vertex $(u,v,k)$ of the branch $B_{uv}$ is $\mathrm{col}(u)+k+1$ (`hcol`).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 5, p. 81, statement 5.8.1, and Section 8, p. 102 (the graph induced on V(L(H)) and V(P) is the line graph of a bipartite graph H')

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem outcome1_parity {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : W ⊕ (W × W × ℕ)) (hc₁ : IsHVertex J R c₁) (hc₂ : IsHVertex J R c₂)
    (hnb : ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ HDelta J R c₁, G.Adj p₁ x) (hd₂ : ∀ x ∈ HDelta J R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂))  :
    ∀ col : W → ZMod 2, (∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) →
      hcol col c₁ + hcol col c₂ = (P.length : ZMod 2) := by sorry

end SPGT.S58
