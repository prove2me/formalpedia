-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.stWeylAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:08.401126+00:00
-- url     : https://prove2.me/submissions/ae40eda8-b22c-4994-aaba-3e425bc1679c

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_0a.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_StWeyl
import Theorems.hex_b3.hex_7e.Thm_Formalism_MainNotions_G_Joints_Lit_weyl_dimension_formula_index_sets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) : StWeylAt := by
  intro n N LL B P
  have h := Formalism.MainNotions.G.Joints.Lit.weyl_dimension_formula_index_sets D n N P.mu (P.dom (Fin.last N))
  rw [h]
  rfl
end Formalism.MainNotions.ColumnSystems.Pf
