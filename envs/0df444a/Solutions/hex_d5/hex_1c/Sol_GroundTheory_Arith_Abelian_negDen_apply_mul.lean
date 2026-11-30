-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.negDen_apply_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:03.266161+00:00
-- url     : https://prove2.me/submissions/d0378549-f9d9-4376-a2b1-5935efdbf996

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Theorems.hex_dd.hex_85.Thm_GroundTheory_Arith_Abelian_algHom_C
import Theorems.hex_d4.hex_98.Thm_GroundTheory_Arith_Abelian_constantCoeff_negDen
import Theorems.hex_de.hex_0d.Thm_GroundTheory_Arith_Abelian_mul_invOfUnit_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {T : Type*} [CommRing T] [Algebra R T] (ψ : MvPowerSeries (Fin 2) R →ₐ[R] T)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    (1 - algebraMap R T W.a₁ * ψ (thirdZ W) - algebraMap R T W.a₃ * ψ (thirdW W)) *
      ψ (MvPowerSeries.invOfUnit (negDen W) 1) = 1 := by
  have := congrArg ψ (mul_invOfUnit_one (constantCoeff_negDen W))
  rwa [map_mul, map_one, negDen, map_sub, map_sub, map_one, map_mul, map_mul, algHom_C,
    algHom_C] at this
end GroundTheory.Arith.Abelian
