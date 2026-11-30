-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.jNorm2W_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:18:51.06605+00:00
-- url     : https://prove2.me/submissions/badcd166-30b4-42e8-a477-e15350b8d732

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_c0.hex_f3.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.Frames
variable {k r : ℕ}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (L : LocBessel k r) (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (μsec) (φ : (Fin r → ℂ) × ℂ → ℂ) :
    jNorm2W L F μsec φ = ∫⁻ p, ENNReal.ofReal (‖φ p‖ ^ 2 * dens L F μsec p) := by
  unfold Formalism.MainNotions.S.ThB.jNorm2W Formalism.QuantumDeterminants.jNormSq dens
  congr 1
  funext p
  congr 1
  try beta_reduce
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hsNormSq_nonneg _)]
  ring
end Formalism.MainNotions.BesselShellMomentBounds
