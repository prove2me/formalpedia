-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.lie_centralZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:14:59.007997+00:00
-- url     : https://prove2.me/submissions/471f8927-1b98-4166-87a3-ee9de52b41ac

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Theorems.hex_52.hex_d2.Thm_GroundTheory_Automorphic_UnitaryAdmissible_coe_centralZ
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (X : (isExpLieAlgebra K n).lieSubalgebra) : ⁅centralZ K n, X⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, coe_centralZ, Algebra.commutes, sub_self]
  rfl
end GroundTheory.Automorphic.UnitaryAdmissible
