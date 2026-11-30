-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.deriv_isometry_symm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:17:45.283535+00:00
-- url     : https://prove2.me/submissions/a364952a-d69e-4214-89f3-dcd6ec9ba78d

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (U : H ≃ₗᵢ[ℂ] H') (f : ℝ → H') :
    deriv (fun t => U.symm (f t)) 0 = U.symm (deriv f 0) := by
  let e : H' ≃L[ℝ] H :=
    { toLinearEquiv := U.symm.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := U.symm.continuous
      continuous_invFun := U.continuous }
  have he : ∀ y, e y = U.symm y := fun y => rfl
  by_cases hd : DifferentiableAt ℝ f 0
  · exact ((e : H' →L[ℝ] H).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun t => U.symm (f t)) 0 := fun h =>
      hd ((e.comp_differentiableAt_iff (f := f) (x := 0)).1 h)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', map_zero]
end Formalism.MainNotions.LeviCoordinates
