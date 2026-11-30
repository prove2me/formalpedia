-- Prove2me | Theorems.hex_30.hex_6e.Thm_OAI_Saxl_dominated_support
-- name    : OAI.Saxl.dominated_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:51:10.441988+00:00
-- url     : https://prove2.me/theorems/306e5230-3c84-4978-be31-b7b85ac18b03
-- title:
--   Specht modules of shapes dominated by the staircase map nontrivially into the staircase cyclic module
-- statement:
--   Throughout, $[d]=\{0,1,\dots,d-1\}$. For $n,d\in\mathbb{N}$ let $M_{n,d}$ be the complex vector space of functions on words $w:[n]\to[d]$ (positions $[n]$, letters $[d]$), with basis vectors $\delta_w$ and with the symmetric group $\mathfrak S_n$ acting by $(g\cdot f)(w)=f(w\circ g)$, so that $g\cdot\delta_w=\delta_{w\circ g^{-1}}$. Identifying a letter of $[d^2]$ with a pair of letters in $[d]\times[d]$, a word $w$ over $[d^2]$ is a pair $(w^{(1)},w^{(2)})$ of words over $[d]$, and $(x\boxtimes y)(w)=x(w^{(1)})\,y(w^{(2)})$ defines an $\mathfrak S_n$-equivariant isomorphism $M_{n,d}\otimes M_{n,d}\cong M_{n,d^2}$ (diagonal action on the tensor product).
--
--   A Young diagram $\lambda$ is a finite set of cells $(i,j)\in\mathbb{N}^2$ (row $i$, column $j$) closed under moving up or to the left; $\lambda_i$ is the length of row $i$ (zero for empty rows) and $\ell(\lambda)$ the number of nonempty rows. A tableau of shape $\lambda$ with $|\lambda|=n$ is any bijection $t:[n]\to\lambda$ from positions to cells. Its row word $r_t:[n]\to[\ell(\lambda)]$ sends $p$ to the row of $t(p)$; its column group $C_t\le\mathfrak S_n$ consists of the permutations $g$ such that $t(g(p))$ and $t(p)$ lie in the same column for every $p$; its polytabloid is $e_t=\sum_{g\in C_t}\operatorname{sgn}(g)\,g\cdot\delta_{r_t}\in M_{n,\ell(\lambda)}$; and the Specht module $S^t\subseteq M_{n,\ell(\lambda)}$ is the span of the vectors $g\cdot e_t$, $g\in\mathfrak S_n$.
--
--   The staircase of size $m$ is $\delta_m=\{(i,j)\in\mathbb{N}^2: i+j<m\}$; its row $i$ has $m-i$ cells for $i<m$, it has $m$ rows, and $|\delta_m|=m(m+1)/2$. Let $t_m$ be a fixed (canonical) tableau of $\delta_m$, and let $t_m^{*}$ be its transpose, $t_m^*(p)=(j,i)$ whenever $t_m(p)=(i,j)$; this is again a tableau of $\delta_m$ because $\delta_m$ is self-conjugate, and its column group $C_{t_m^*}$ is the group of permutations preserving the rows of $t_m$. The staircase vector and the staircase cyclic module are
--
--   $$\Omega_m=e_{t_m^*}\boxtimes e_{t_m}\in M_{n,m^2},\qquad C_m=\operatorname{span}\{g\cdot\Omega_m: g\in\mathfrak S_n\}\subseteq M_{n,m^2},\qquad n=|\delta_m|.$$
--
--   For Young diagrams $\lambda,\mu$, say that $\lambda$ dominates $\mu$, written $\lambda\trianglerighteq\mu$, if $\sum_{i<k}\mu_i\le\sum_{i<k}\lambda_i$ for every $k\in\mathbb{N}$.
--
--   **Theorem.** Let $m\ge1$, $n=m(m+1)/2$, let $\mu$ be a Young diagram and $t:[n]\to\mu$ a tableau of shape $\mu$ (so $|\mu|=n$). If the staircase dominates $\mu$, then there is a nonzero $\mathfrak S_n$-equivariant linear map $f:S^t\to C_m$:
--
--   $$\delta_m\trianglerighteq\mu\quad\Longrightarrow\quad\exists\,f\in\operatorname{Hom}_{\mathfrak S_n}(S^t,C_m),\ f\neq0.$$
--
--   Since $S^t$ is irreducible, such an $f$ is injective, so $S^t$ occurs as a subrepresentation of $C_m$. The polytabloid $e_{t_m^*}$ also lies in $S^{t_m}$, so $C_m$ is contained in the image of $S^{t_m}\otimes S^{t_m}$ under the injective map $x\otimes y\mapsto x\boxtimes y$. The theorem therefore shows that every Specht module of a shape dominated by the staircase occurs in the tensor square of the staircase Specht module. It settles the dominated case of the induction over the size of the staircase.
--
--   **Formalization Note** Dominance is `Dominates (staircase m) μ`, i.e. `rowPrefix μ k ≤ rowPrefix (staircase m) k` for all `k`, where `rowPrefix μ k` is the sum of the first `k` row lengths. Equivariant maps are `Representation.IntertwiningMap`, $C_m$ is `staircaseCyclic m`, and the tableau `t` is an arbitrary bijection `Fin (staircase m).card ≃ μ.cells`, not necessarily standard. The hypothesis $m\ge1$ is part of the statement but is not used in the proof.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/DominatedSupport.lean#L158-L208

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
import Definitions.hex_f7.hex_61.Def_OAI_RepresentationTheory_Saxl_StripExtension
import Definitions.hex_4d.hex_95.Def_OAI_RepresentationTheory_Saxl_SizedStrips
import Definitions.hex_b2.hex_f0.Def_OAI_RepresentationTheory_Saxl_HorizontalRemoval
import Definitions.hex_46.hex_b3.Def_OAI_RepresentationTheory_Saxl_YoungRule
import Definitions.hex_7f.hex_2e.Def_OAI_RepresentationTheory_Saxl_CyclicTensor
import Definitions.hex_9a.hex_fe.Def_OAI_RepresentationTheory_Saxl_RepeatedProjection
import Definitions.hex_9f.hex_05.Def_OAI_RepresentationTheory_Saxl_StaircaseSign
import Definitions.hex_f1.hex_aa.Def_OAI_RepresentationTheory_Saxl_DominatedQuotient
import Definitions.hex_c9.hex_e4.Def_OAI_RepresentationTheory_Saxl_DominatedSupport

open OAI OAI.Saxl
open scoped TensorProduct
universe uX uY

theorem OAI.Saxl.dominated_support (m : ℕ) (_hm : 1 ≤ m) (μ : YoungDiagram)
    (t : Tableau (staircase m).card μ) (hμ : Dominates (staircase m) μ) :
    ∃ f : Representation.IntertwiningMap (spechtRep t)
      (staircaseCyclic m).toRepresentation, f ≠ 0 := by sorry
