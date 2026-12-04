-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.wt_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:20:07.580468+00:00
-- url     : https://prove2.me/submissions/6770e35b-3b3b-4bc9-a07a-1f4b0a77b231

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_b2.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange
import Theorems.hex_a0.hex_b2.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_CoordinateScalingProducts_gv_cs
import Theorems.hex_5f.hex_58.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_CoordinateScalingProducts_jac_cs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
open Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
theorem _root_.solution {r k : ℕ} (hk : 1 ≤ k) (T T' sc : ℝ) (q : (Fin r → ℂ) × ℂ) :
    wtLoc k T T' (coordSc r sc q) = lamW r k sc *
      ((∏ a : Fin r, ‖q.1 a‖ ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 2))) * (Complex.normSq q.2 - T * T') ^ (k - 1)) := by
  rw [wtLoc, gv_cs, jac_cs, lamW, mul_pow, ← Finset.prod_pow]
  have h : ∀ a ∈ (Finset.univ : Finset (Fin r)),
      (‖lam r sc a * q.1 a‖ ^ 2) ^ (k - 1) * (‖lam r sc a * q.1 a‖ ^ 4) ^ (r - a.1) =
        ‖lam r sc a‖ ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 2)) * ‖q.1 a‖ ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 2)) := by
    intro a _
    have e : 2 * (Formalism.QuantumDeterminants.Mdim k r a - 2) = 2 * (k - 1) + 4 * (r - a.1) := by
      unfold Formalism.QuantumDeterminants.Mdim
      omega
    rw [e, norm_mul]
    ring
  have hp := Finset.prod_congr rfl h
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hp
  linear_combination (Complex.normSq q.2 - T * T') ^ (k - 1) * hp
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
