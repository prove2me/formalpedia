-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_gPos_inv_det_c8ad1b2c5e02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:01.346156+00:00
-- url     : https://prove2.me/submissions/1fada67b-cf4f-4cc1-85bd-4c9e96b52eef

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Theorems.hex_1a.hex_1b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_gPos_mul
import Theorems.hex_e1.hex_05.Thm_Formalism_MainNotions_G_LatticeSystems_jd_gPos_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v : Fin P.nV) (s : Fin (P.n' v)) (A : GL (Fin (P.m + 1)) (P.Qq v)) :
    (P.gPos v s ((A⁻¹ : GL (Fin (P.m + 1)) (P.Qq v)) : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v))).det =
      (P.gPos v s (A : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v))).det⁻¹ := by
  have h1 : P.gPos v s ((A⁻¹ : GL _ _) : Matrix _ _ _) * P.gPos v s (A : Matrix _ _ _) = 1 := by
    rw [← jd_gPos_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, jd_gPos_one]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at h2
  exact eq_inv_of_mul_eq_one_left h2
end Formalism.BasicNotions.Examples₂.NZ
