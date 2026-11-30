-- Prove2me | Theorems.hex_08.hex_d1.Thm_OAI_MainGap_scalarCuntzLE_iff_finite
-- name    : OAI.MainGap.scalarCuntzLE_iff_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T10:47:30.551269+00:00
-- url     : https://prove2.me/theorems/08d1b90b-016f-4c19-b455-8bf5534f3750
-- title:
--   Scalar Cuntz comparison agrees with comparison of $1\times1$ matrices
-- statement:
--   Let $A$ be a C*-algebra, not necessarily unital. For $u,v\in A$ write $u\precsim v$ (scalar Cuntz comparison) if
--   $$u\in\overline{\{\,w^*\,v\,w:\ w\in A\,\}}.$$
--   For matrices $d\in M_n(A)$ and $v\in M_m(A)$ write $d\precsim v$ if there is a sequence of rectangular matrices $r_j\in M_{m\times n}(A)$ with $r_j^*\,v\,r_j\to d$ in the C*-algebra $M_n(A)$. Then for all $u,v\in A$, with $(u),(v)\in M_1(A)$ the corresponding $1\times1$ matrices,
--   $$u\precsim v\quad\Longleftrightarrow\quad (u)\precsim(v).$$
--   No positivity is assumed.
--
--   The scalar form is convenient for closure arguments in $A$, while the matrix form is the setting in which block sums and proper infiniteness are expressed; this equivalence moves statements between the two. For example, transitivity of the scalar relation follows from transitivity of the matrix relation.
--
--   **Formalization Note** The scalar relation is `ScalarCuntzLE u v`, the matrix relation is `FiniteCuntzLE` on `CStarMatrix`, and $(u)$ is `scalarCorner u`. A spectral-order instance on $A$ is in scope but plays no role.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CStarAlgebra/PureInfiniteness/IdealDetection.lean#L124-L145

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

open OAI OAI.MainGap
open Filter
open scoped Topology CStarAlgebra ComplexOrder InnerProductSpace
attribute [local instance] OAI.MainGap.idealDetectionOrder
attribute [local instance] OAI.MainGap.idealDetectionStarOrder
variable {A : Type*} [NonUnitalCStarAlgebra A]

theorem OAI.MainGap.scalarCuntzLE_iff_finite (u v : A) :
    ScalarCuntzLE u v ↔ FiniteCuntzLE (scalarCorner u) (scalarCorner v) := by sorry
