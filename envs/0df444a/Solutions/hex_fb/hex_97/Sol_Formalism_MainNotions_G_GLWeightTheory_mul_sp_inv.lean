-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mul_sp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:43:54.352886+00:00
-- url     : https://prove2.me/submissions/023e1ccf-ebf3-4c5e-8613-ffb01b613cf9

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_07.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GenericMatrixEvaluationDet
import Theorems.hex_24.hex_89.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_sp_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type*} [CommRing R] {n : ℕ} {K : Type*} [CommRing K] (j : R →+* K)
  (g0 g0inv : Matrix (Fin n) (Fin n) K)
variable {g0 g0inv}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (h : g0 * g0inv = 1) :
    g0.det * mul_sp j g0 g0inv h (IsLocalization.Away.invSelf (S := GLCoord R n) (genMat R n).det) = 1 := by
  have h' := congrArg (mul_sp j g0 g0inv h)
    (IsLocalization.Away.mul_invSelf (S := GLCoord R n) (genMat R n).det)
  rw [map_mul, mul_sp_alg, generic_matrix_evaluation_det, map_one] at h'
  exact h'
end Formalism.MainNotions.G.GLWeightTheory
