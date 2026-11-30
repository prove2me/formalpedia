-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_gKernel_isHomogeneous_3d065eac3697
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:09:50.683509+00:00
-- url     : https://prove2.me/submissions/8ff085a5-0e6e-4586-8556-517d74420c30

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
theorem _root_.solution (k : ℕ) : (gKernel ℝ k).IsHomogeneous (2 * k) := by
  unfold gKernel
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hj : j < k := Finset.mem_range.mp hj
  refine IsHomogeneous.sub ?_ ?_
  · have := (isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) (2 * j + 1)).mul
      (isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) (2 * k - 1 - 2 * j))
    have e : 2 * j + 1 + (2 * k - 1 - 2 * j) = 2 * k := by omega
    rw [e] at this
    exact this
  · have := (isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) (2 * j)).mul
      (isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) (2 * k - 2 * j))
    have e : 2 * j + (2 * k - 2 * j) = 2 * k := by omega
    rw [e] at this
    exact this
end GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
