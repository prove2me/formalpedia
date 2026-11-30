-- Prove2me | Theorems.hex_37.hex_10.Thm_OAI_Saxl_stripRemove_horizontal
-- name    : OAI.Saxl.stripRemove_horizontal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:39:09.000024+00:00
-- url     : https://prove2.me/theorems/37103202-8f45-44b7-a093-b2d269d4ad24
-- title:
--   Deleting the bottom cells of the first $t$ columns of a Young diagram removes a horizontal strip
-- statement:
--   A Young diagram $\mu$ is a finite set of cells $(i,j)\in\mathbb{N}^2$ (row $i$, column $j$, both counted from $0$) that is closed under moving up or to the left; $\mu_i$ is the length of row $i$, $|\mu|$ the number of cells and $\ell(\mu)$ the number of nonempty rows. Equivalently, $\mu$ is given by weakly decreasing row lengths $\mu_0\ge\mu_1\ge\cdots$, and $(i,j)\in\mu$ if and only if $j<\mu_i$. A pair $\eta\subseteq\mu$ is a horizontal strip if no two cells of $\mu\setminus\eta$ lie in the same column.
--
--   For $t\in\mathbb{N}$ let $\mu^{\downarrow t}$ be the Young diagram with row lengths $\mu^{\downarrow t}_i=\max(\mu_i-t,0)+\min(t,\mu_{i+1})$ for $i\in\mathbb{N}$; these satisfy $\mu_{i+1}\le\mu^{\downarrow t}_i\le\mu_i$ and decrease weakly in $i$. Equivalently, $\mu^{\downarrow t}$ arises from $\mu$ by deleting the lowest cell of each nonempty column among the first $t$ columns. The theorem states that for every Young diagram $\mu$ and every $t\in\mathbb{N}$, $\mu^{\downarrow t}\subseteq\mu$ is a horizontal strip:
--
--   $$
--   \mu^{\downarrow t}\subseteq\mu\qquad\text{and}\qquad (i,j),(i',j)\in\mu\setminus\mu^{\downarrow t}\ \Longrightarrow\ i=i'.
--   $$
--
--   Since $|\mu|-|\mu^{\downarrow t}|=\min(t,\mu_0)$ (a separate counting lemma), this produces, for any requested size up to the first row length, a horizontal strip that can be peeled off $\mu$. It is the basic move in the construction of chains of horizontal strips behind the sufficiency part of Young's rule.
--
--   **Formalization Note** The diagram $\mu^{\downarrow t}$ is `stripRemove μ t`, the set of cells $(i,j)\in\mu$ with $j$ less than `stripRow μ t i`, which is $\mu_i-t+\min(t,\mu_{i+1})$ with truncated natural-number subtraction, i.e. $\max(\mu_i-t,0)+\min(t,\mu_{i+1})$. `HorizontalStrip η μ` is the conjunction of $\eta\le\mu$ and the column condition.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/HorizontalRemoval.lean#L75-L91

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

open OAI OAI.Saxl
open scoped TensorProduct

theorem OAI.Saxl.stripRemove_horizontal (μ : YoungDiagram) (t : ℕ) : HorizontalStrip (stripRemove μ t) μ := by sorry
