-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.gAt_X_one_sub_gAt_X_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:59.079001+00:00
-- url     : https://prove2.me/submissions/51ea134a-69be-414e-8744-320c27cf7e34

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_bf.hex_04.Thm_GroundTheory_Arith_Abelian_X_sub_X_mul_divDiff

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
theorem _root_.solution :
    gAt W (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) - gAt W (MvPowerSeries.X 0) =
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) * divDiff (formalG W) :=
  (X_sub_X_mul_divDiff (formalG W)).symm
end GroundTheory.Arith.Abelian
