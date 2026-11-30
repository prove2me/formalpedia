-- Prove2me | Theorems.hex_29.hex_c3.Thm_OAI_Saxl_pieri_strip_restriction
-- name    : OAI.Saxl.pieri_strip_restriction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:27:20.87499+00:00
-- url     : https://prove2.me/theorems/29c3565e-09f5-4bd1-b600-be773fc346a6
-- title:
--   A nonzero Pieri restriction map between Specht modules for a horizontal strip
-- statement:
--   Write $[m]=\{0,1,\dots,m-1\}$ and let $S_m$ be the symmetric group on $[m]$. For $m,d\in\mathbb{N}$ let $W_{m,d}$ be the space of functions from words $w:[m]\to[d]$ to $\mathbb{C}$, on which $S_m$ acts by $(g\cdot x)(w)=x(w\circ g)$; thus the indicator $\delta_w$ of a word is sent to $\delta_{w\circ g^{-1}}$. A Young diagram $\lambda$ is a finite set of cells $(i,j)\in\mathbb{N}^2$ ($i$ the row, $j$ the column) that is closed under moving up or to the left; $|\lambda|$ is its number of cells and $\ell(\lambda)$ its number of rows. A tableau of shape $\lambda$ on $[m]$ is a bijection $t:[m]\to\lambda$ (so $|\lambda|=m$). Its row word $r_t:[m]\to[\ell(\lambda)]$ sends $k$ to the row of $t(k)$; its column group $C_t\le S_m$ consists of the permutations $g$ such that $t(g(k))$ and $t(k)$ lie in the same column for every $k$; its polytabloid is $e_t=\sum_{g\in C_t}\operatorname{sgn}(g)\,g\cdot\delta_{r_t}\in W_{m,\ell(\lambda)}$; and its Specht module $S^t\subseteq W_{m,\ell(\lambda)}$ is the $S_m$-invariant subspace spanned by $\{g\cdot e_t: g\in S_m\}$, with the restricted action.
--
--   For Young diagrams $\nu\subseteq\mu$, the skew shape $\mu/\nu$ is a *horizontal strip* if $\mu\setminus\nu$ contains at most one cell in each column. For tableaux $s:[a]\to\nu$ and $t:[n]\to\mu$ with $\nu\subseteq\mu$, let $\iota_{s,t}:[a]\to[n]$, $\iota_{s,t}(k)=t^{-1}(s(k))$, be the injective map sending a position of $s$ to the position that $t$ assigns to the same cell.
--
--   Let $\nu\subseteq\mu$ be Young diagrams such that $\mu/\nu$ is a horizontal strip, let $s:[a]\to\nu$ and $t:[n]\to\mu$ be tableaux, and write $\iota=\iota_{s,t}$. Then there is a linear map $F:S^t\to S^s$ with $F\neq0$ such that, for all $g\in S_n$ and $h\in S_a$ with $g(\iota(k))=\iota(h(k))$ for every $k\in[a]$,
--   $$
--   F(g\cdot x)=h\cdot F(x)\qquad\text{for all }x\in S^t .
--   $$
--
--   In particular, $F$ is a nonzero homomorphism of representations of the subgroup of $S_n$ that maps $\iota([a])$ onto itself (a copy of $S_a\times S_{n-a}$), from $S^t$ to $S^s$, where this subgroup acts on $S^s$ through its action on $\iota([a])$ and the permutations of the strip positions act trivially. This is the existence part of the horizontal-strip Pieri rule, realized concretely in the polytabloid model.
--
--   **Formalization Note** The strip condition is `HorizontalStrip ν μ` (its first component `hs.1` is the inclusion $\nu\subseteq\mu$), $\iota$ is `tableauInclusion s t hs.1`, $S^t$ is the submodule `Specht t` with action `spechtRep t`, and $F$ is a linear map whose equivariance is stated only for compatible pairs $(g,h)$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/PieriRestriction.lean#L201-L222

import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit
import Definitions.hex_29.hex_e6.Def_OAI_RepresentationTheory_Saxl_BandGlue
import Definitions.hex_ac.hex_11.Def_OAI_RepresentationTheory_Saxl_SignEquivalence
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction

open OAI OAI.Saxl
open scoped TensorProduct

theorem OAI.Saxl.pieri_strip_restriction {a n : ℕ} {ν μ : YoungDiagram}
    (s : Tableau a ν) (t : Tableau n μ) (hs : HorizontalStrip ν μ) :
    ∃ F : Specht t →ₗ[ℂ] Specht s, F ≠ 0 ∧
      ∀ (g : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin a)),
        (∀ k, g (tableauInclusion s t hs.1 k) = tableauInclusion s t hs.1 (h k)) →
        ∀ x, F (spechtRep t g x) = spechtRep s h (F x) := by sorry
