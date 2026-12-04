-- Prove2me | solution 1 for Formalism.L2.Col.chiW_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:47:12.668377+00:00
-- url     : https://prove2.me/submissions/6fb806be-deee-45ab-bb3d-1d294fa5094e

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Theorems.hex_87.hex_9c.Thm_Formalism_L2_Col_chiW_apply
import Theorems.hex_68.hex_be.Thm_Formalism_L2_Col_rhoK_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : DomWeight n) (t : Kˣ) :
    chiW K lam (brpSc K t) = (t : K) ^ (wsum lam * (Module.finrank K (VV K (oneW lam)) : ℤ)) := by
  rw [chiW_apply, rhoK_scalar, LinearMap.det_smul, map_one, mul_one, zpow_mul, zpow_natCast]
end Formalism.L2.Col
