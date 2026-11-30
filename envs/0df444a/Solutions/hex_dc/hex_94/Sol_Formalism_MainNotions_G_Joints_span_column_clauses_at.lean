-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.span_column_clauses_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:58.182142+00:00
-- url     : https://prove2.me/submissions/c36ca7a8-8bb7-4342-a9d9-cb6cb7d5a36f

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_87.hex_8f.Thm_Formalism_MainNotions_G_Joints_col_clause1
import Theorems.hex_6e.hex_84.Thm_Formalism_MainNotions_G_Joints_col_clause2
import Theorems.hex_19.hex_1f.Thm_Formalism_MainNotions_G_Joints_col_clause3
import Theorems.hex_22.hex_b1.Thm_Formalism_MainNotions_G_Joints_col_clause4
import Theorems.hex_88.hex_23.Thm_Formalism_MainNotions_G_Joints_col_clause5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Formalism.MainNotions.PlaneGramData.ColumnDegreeBoundAtRing O := by
  intro N r _ LL d P
  exact ⟨fun c Jc i => col_clause1 O P.mu c Jc i, fun i => col_clause2 P i, fun c i h => col_clause3 P c i h,
    fun c hc i => col_clause4 P c hc i, fun c hc hcov I hI => col_clause5 O P c hc hcov I hI⟩
end Formalism.MainNotions.G.Joints
