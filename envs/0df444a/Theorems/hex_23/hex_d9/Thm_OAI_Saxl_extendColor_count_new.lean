-- Prove2me | Theorems.hex_23.hex_d9.Thm_OAI_Saxl_extendColor_count_new
-- name    : OAI.Saxl.extendColor_count_new
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:31:55.19982+00:00
-- url     : https://prove2.me/theorems/23d9c0d4-63ab-4932-b12e-37b5af06ba35
-- title:
--   The fresh color of an extended coloring occupies exactly $n-a$ positions
-- statement:
--   Let $a,n\in\mathbb{N}$, write $[m]=\{0,1,\dots,m-1\}$, let $i:[a]\to[n]$ be injective and let $c:[a]\to\mathbb{N}$ be a coloring. For $p\in\mathbb{N}$, the *extension of $c$ along $i$ by the color $p$* is the coloring $c^{i,p}:[n]\to\mathbb{N}$,
--   $$
--   c^{i,p}(x)=\begin{cases}c(k), & \text{if } x=i(k) \text{ for some } k\in[a],\\ p, & \text{if } x\notin i([a]).\end{cases}
--   $$
--
--   Let $q\in\mathbb{N}$ and assume $c(k)\le q$ for every $k\in[a]$. Then the fresh color $q+1$ of the extension $c^{i,q+1}$ is used exactly $n-a$ times:
--   $$
--   \#\{x\in[n]:\ c^{i,q+1}(x)=q+1\}=n-a .
--   $$
--
--   The hypothesis $c\le q$ ensures that no old position already carries the color $q+1$. In the inductive construction of strip colorings, this computes the size of the color class of a newly added horizontal strip as the difference of the sizes of the two diagrams.
--
--   **Formalization Note** $c^{i,q+1}$ is `extendColor i c (q+1)`. The right-hand side `n-a` is truncated natural subtraction, but $a\le n$ holds automatically because $i$ is injective, so no truncation occurs.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/StripExtension.lean#L103-L116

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

open OAI OAI.Saxl
open scoped TensorProduct

theorem OAI.Saxl.extendColor_count_new {a n : ℕ} (i : Fin a ↪ Fin n) (c : Fin a → ℕ) (q : ℕ)
    (hc : ∀ x, c x ≤ q) :
    (Finset.univ.filter (fun x => extendColor i c (q+1) x = q+1)).card = n-a := by sorry
