-- Prove2me | solution 1 for GlobalTheory.ThetaNorm.norm_sq_riemannThetaTerm_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:24.579869+00:00
-- url     : https://prove2.me/submissions/33dfcc52-dcf7-4025-9050-ea30a3a7af3c

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_87.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UnfoldZn
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaNorm
namespace GlobalTheory.ThetaNorm
theorem _root_.solution {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : τ.IsSymm) (a b y : Fin g → ℝ) (n : Fin g → ℤ) :
    ‖riemannThetaTerm a b τ (τ *ᵥ fun i => (y i : ℂ)) n‖ ^ 2 *
        Real.exp (-2 * π * (y ⬝ᵥ τ.map Complex.im *ᵥ y)) =
      Real.exp (-2 * π * ((y + (fun i => (n i : ℝ)) + a) ⬝ᵥ
        τ.map Complex.im *ᵥ (y + (fun i => (n i : ℝ)) + a))) := by
  have hs : (τ.map Complex.im).IsSymm := h.map _
  have e1 : (fun i => ((τ *ᵥ fun i => (y i : ℂ)) i).im) = τ.map Complex.im *ᵥ y := by
    funext i
    simp [mulVec, dotProduct]
  have e2 : y + (fun i => (n i : ℝ)) + a = y + fun i => (n i : ℝ) + a i := by
    rw [add_assoc]; rfl
  rw [norm_riemannThetaTerm, e1, e2, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  generalize (fun i => (n i : ℝ) + a i) = u
  have e3 : y ⬝ᵥ τ.map Complex.im *ᵥ u = u ⬝ᵥ τ.map Complex.im *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, e3]
  push_cast
  ring
end GlobalTheory.ThetaNorm
