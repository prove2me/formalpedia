-- Prove2me | Theorems.hex_45.hex_69.Thm_OAI_Saxl_young_invariant_functional
-- name    : OAI.Saxl.young_invariant_functional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:41:34.883316+00:00
-- url     : https://prove2.me/theorems/45691b67-8523-4f79-b878-dd6aa687ab5b
-- title:
--   Young's rule, sufficiency: a dominating Specht module has a nonzero Young-subgroup-invariant functional
-- statement:
--   Throughout, $[n]=\{0,1,\dots,n-1\}$ and $S_n$ is the symmetric group on $[n]$. For $n,d\in\mathbb{N}$ let $W_{n,d}$ be the space of complex-valued functions on words $w:[n]\to[d]$, with basis vectors $e_w$ (the indicator function of $w$); $S_n$ acts by permuting positions, $(g\cdot x)(w)=x(w\circ g)$, so that $g\cdot e_w=e_{w\circ g^{-1}}$. Thus $W_{n,d}\cong(\mathbb{C}^d)^{\otimes n}$ with $S_n$ permuting the tensor factors. A Young diagram $\mu$ is a finite set of cells $(i,j)\in\mathbb{N}^2$ (row $i$, column $j$, both counted from $0$) that is closed under moving up or to the left; $\mu_i$ is the length of row $i$, $|\mu|$ the number of cells and $\ell(\mu)$ the number of nonempty rows. A tableau of shape $\mu$ on $n$ positions is a bijection $t:[n]\to\mu$ (so $n=|\mu|$). Its row word $r_t:[n]\to[\ell(\mu)]$ sends $i$ to the row of the cell $t(i)$, and its column group $C_t\le S_n$ consists of the permutations $g$ such that $t(g(i))$ lies in the same column as $t(i)$ for every $i$. The polytabloid of $t$ is $e_t=\sum_{g\in C_t}\operatorname{sgn}(g)\,g\cdot e_{r_t}\in W_{n,\ell(\mu)}$, and the Specht module $S^t=\operatorname{span}_{\mathbb{C}}\{g\cdot e_t:g\in S_n\}\subseteq W_{n,\ell(\mu)}$ is a representation of $S_n$ under the restricted action. For every Young diagram $\tau$ fix a reference tableau $T_\tau$ of shape $\tau$ on $|\tau|$ positions (a fixed enumeration of its cells).
--
--   For a Young diagram $\lambda$ and $q\in\mathbb{N}$ write $P_q(\lambda)=\sum_{i<q}\lambda_i$ for the number of cells in the first $q$ rows. A diagram $\tau$ dominates $\theta$, written $\tau\trianglerighteq\theta$, if $P_q(\theta)\le P_q(\tau)$ for every $q\in\mathbb{N}$.
--
--   Let $\theta$ and $\tau$ be Young diagrams with $|\tau|=|\theta|=N$ and $\tau\trianglerighteq\theta$. Then there exist a word $a:[N]\to[\ell(\theta)]$ of content $\theta$ and a nonzero linear functional $\lambda$ on $S^{T_\tau}$ that is invariant under the stabilizer of $a$:
--
--   $$
--   |a^{-1}(j)|=\theta_j\ \ \bigl(j\in[\ell(\theta)]\bigr),\qquad\lambda\neq0,\qquad\lambda(g\cdot x)=\lambda(x)\ \ \text{for all }x\in S^{T_\tau}\text{ and }g\in S_N\text{ with }a\circ g=a.
--   $$
--
--   The stabilizer of $a$ is a Young subgroup $S_\theta\cong S_{\theta_0}\times S_{\theta_1}\times\cdots$, so the theorem says that the restriction of the Specht module of $\tau$ to this Young subgroup has a nonzero invariant functional. By Frobenius reciprocity this means that the Specht module of $\tau$ is a constituent of the permutation module $M^\theta=\operatorname{Ind}_{S_\theta}^{S_N}\mathbb{C}$: this is the sufficiency half of Young's rule (the Kostka number $K_{\tau\theta}$ is positive whenever $\tau\trianglerighteq\theta$), in the form used to build equivariant maps from word spaces onto Specht modules.
--
--   **Formalization Note** $T_\tau$ is `shapeTableau τ`, the canonical enumeration of the cells by `Fin τ.card`; $\ell(\theta)$ is `θ.colLen 0` and $\theta_j$ is `θ.rowLen j`. `Dominates τ θ` is the prefix-sum condition alone, so equality of sizes is a separate hypothesis.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/YoungRule.lean#L117-L173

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

open OAI OAI.Saxl
open scoped TensorProduct

theorem OAI.Saxl.young_invariant_functional (θ τ : YoungDiagram)
    (hc : τ.card = θ.card) (hd : Dominates τ θ) :
    ∃ (a : Fin τ.card → Fin (θ.colLen 0)) (l : Module.Dual ℂ (Specht (shapeTableau τ))),
      l ≠ 0 ∧
      (∀ j, (Finset.univ.filter (fun i => a i = j)).card = θ.rowLen j) ∧
      (∀ g : Equiv.Perm (Fin τ.card), a ∘ g = a →
        ∀ x, l (spechtRep (shapeTableau τ) g x) = l x) := by sorry
