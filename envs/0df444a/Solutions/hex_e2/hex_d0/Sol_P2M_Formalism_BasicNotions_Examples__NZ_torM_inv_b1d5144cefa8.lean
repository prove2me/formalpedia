-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_torM_inv_b1d5144cefa8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:07.655689+00:00
-- url     : https://prove2.me/submissions/3e1e40d6-295f-4d2b-9737-c5b79b99cc61

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI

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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v0 a0 v) : (((torM P v0 a0 v)⁻¹ : GL (Fin (P.m + 1)) (P.Qq v)) : Matrix _ _ _) =
    Matrix.diagonal fun a => (dT P v0 a0 v a)⁻¹ := by
  rw [Matrix.coe_units_inv]
  refine Matrix.inv_eq_left_inv ?_
  show Matrix.diagonal _ * Matrix.diagonal (dT P v0 a0 v) = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext a; exact inv_mul_cancel₀ (dT_ne P v0 a0 v a)
end Formalism.BasicNotions.Examples₂.NZ
