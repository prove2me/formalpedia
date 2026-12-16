-- Prove2me | solution 1 for GlobalTheory.T.ample_rigid_finite_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:08:45.039885+00:00
-- url     : https://prove2.me/submissions/3c2e59f2-ad00-4777-a46b-3e30c1b51574

import Mathlib
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrder
import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_fa.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrderStatement
import Theorems.hex_da.hex_ae.Thm_GlobalTheory_AmpleFiniteOrder_finiteOrder_of_const_of_cube


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AmpleRigid
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.AmpleRigid.ConstSt → GlobalTheory.AmpleRigid.CubeSt → GlobalTheory.AmpleRigid.FiniteOrderSt := by
  first | exact @GlobalTheory.AmpleFiniteOrder.finiteOrder_of_const_of_cube | exact GlobalTheory.AmpleFiniteOrder.finiteOrder_of_const_of_cube | (intros; apply GlobalTheory.AmpleFiniteOrder.finiteOrder_of_const_of_cube <;> assumption)
end _root_.GlobalTheory.T
