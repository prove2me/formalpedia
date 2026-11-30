-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.wAt_eq_mul_gAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:53.137408+00:00
-- url     : https://prove2.me/submissions/ba9f7933-6e5a-4885-b8b7-2cf461745f1a

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_24.hex_c1.Thm_GroundTheory_Arith_Abelian_formalW_eq_X_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {τ : Type*} {u : MvPowerSeries τ R}
    (hu : MvPowerSeries.constantCoeff u = 0) : wAt W u = u * gAt W u := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hu
  rw [wAt, gAt, formalW_eq_X_mul, ← PowerSeries.coe_substAlgHom hs, map_mul,
    PowerSeries.substAlgHom_X]
end GroundTheory.Arith.Abelian
