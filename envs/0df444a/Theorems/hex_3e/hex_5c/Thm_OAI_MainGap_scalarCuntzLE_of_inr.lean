-- Prove2me | Theorems.hex_3e.hex_5c.Thm_OAI_MainGap_scalarCuntzLE_of_inr
-- name    : OAI.MainGap.scalarCuntzLE_of_inr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T10:53:36.595348+00:00
-- url     : https://prove2.me/theorems/3e5c73da-1381-4ec8-8ca5-30e704f60f56
-- title:
--   Cuntz comparison in the unitization descends to the algebra
-- statement:
--   Let $A$ be a C*-algebra, not necessarily unital, with its usual order, and let $\tilde A=\mathbb{C}\oplus A$ be its unitization, in which $x\in A$ is identified with $(0,x)$. In a C*-algebra $B$ write $u\precsim_B v$ if $u\in\overline{\{\,w^*\,v\,w:\ w\in B\,\}}$. Let $u,v\in A$ with $v\ge0$. Then
--   $$u\precsim_{\tilde A}v\ \Longrightarrow\ u\precsim_A v,$$
--   that is, if $u$ is a limit of elements $w^*vw$ with $w\in\tilde A$, then it is also a limit of such elements with $w\in A$. No positivity is assumed on $u$.
--
--   This allows comparisons obtained in the unitization, for instance by results that need a unit, to be transferred back to the original non-unital algebra.
--
--   **Formalization Note** The hypothesis is `ScalarCuntzLE (Unitization.inr u) (Unitization.inr v)` in `Unitization ℂ A`, and the conclusion is `ScalarCuntzLE u v` in $A$. The order is `CStarAlgebra.spectralOrder`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CStarAlgebra/PureInfiniteness/IdealComparison.lean#L117-L158

import Mathlib
import Definitions.hex_6f.hex_b9.Def_IndividualStrongInfiniteness
import Definitions.hex_82.hex_95.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_ClosedIdeal
import Definitions.hex_7a.hex_ea.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_PositiveFunctional
import Definitions.hex_ae.hex_e3.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Representation
import Definitions.hex_c9.hex_7a.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Hereditary
import Definitions.hex_3a.hex_57.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Comparison
import Definitions.hex_92.hex_2e.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_OrthogonalSlots
import Definitions.hex_f8.hex_9c.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Cutoffs
import Definitions.hex_ce.hex_2a.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_ChoicePairs
import Definitions.hex_69.hex_cb.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_FourChoices
import Definitions.hex_83.hex_4b.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Defect
import Definitions.hex_7f.hex_c5.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Ultrafilter
import Definitions.hex_08.hex_3e.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Avoidance
import Definitions.hex_5a.hex_db.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Graph
import Definitions.hex_6c.hex_25.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Nonvanishing
import Definitions.hex_5f.hex_be.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Compression
import Definitions.hex_c6.hex_fa.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Shrinking
import Definitions.hex_2f.hex_3d.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Products
import Definitions.hex_70.hex_97.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Separation
import Definitions.hex_c6.hex_11.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_IdealDetection
import Definitions.hex_ee.hex_b8.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_IdealComparison

open OAI OAI.MainGap
open Filter
open scoped Topology CStarAlgebra ComplexOrder InnerProductSpace
attribute [local instance] OAI.MainGap.idealComparisonNonUnitalPartialOrder
attribute [local instance] OAI.MainGap.idealComparisonNonUnitalStarOrderedRing
variable {A : Type*} [NonUnitalCStarAlgebra A]

theorem OAI.MainGap.scalarCuntzLE_of_inr {u v : A} (hv : 0 ≤ v)
    (h : ScalarCuntzLE (Unitization.inr u : Unitization ℂ A) (Unitization.inr v)) :
    ScalarCuntzLE u v := by sorry
