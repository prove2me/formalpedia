-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.ordPoint_zero_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:05:10.140584+00:00
-- url     : https://prove2.me/submissions/7171b3f9-fa7a-42c6-98a9-cb80dc0c5da3

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_0b.hex_16.Thm_GroundTheory_Arith_Abelian_aeval_genX
import Theorems.hex_f8.hex_f3.Thm_GroundTheory_Arith_Abelian_aeval_genX_eq_zero_iff
import Theorems.hex_dd.hex_bd.Thm_GroundTheory_Arith_Abelian_valuationInfty_algebraMap_const_eq_one
import Theorems.hex_05.hex_99.Thm_GroundTheory_Arith_Abelian_valuationInfty_genX
import Theorems.hex_85.hex_22.Thm_GroundTheory_Arith_Abelian_valuationPoint_eq_exp
import Theorems.hex_6c.hex_6e.Thm_GroundTheory_Arith_Abelian_valuation_poly_of_one_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {p : F[X]} (hp : p ≠ 0) :
    ordPoint E 0 (algebraMap F[X] E.toAffine.FunctionField p) = -2 * (p.natDegree : ℤ) := by
  have hvF : ∀ c : F, c ≠ 0 → valuationInfty E (algebraMap F E.toAffine.FunctionField c) = 1 :=
    fun c hc => valuationInfty_algebraMap_const_eq_one E hc
  have h := valuation_poly_of_one_lt (valuationInfty E) hvF two_pos (valuationInfty_genX E) hp
  have hne : algebraMap F[X] E.toAffine.FunctionField p ≠ 0 := by
    rw [← aeval_genX]; exact (aeval_genX_eq_zero_iff E p).not.mpr hp
  have h2 := valuationPoint_eq_exp E 0 hne
  rw [valuationPoint_zero_eq, h, exp_inj] at h2
  linarith
end GroundTheory.Arith.Abelian
