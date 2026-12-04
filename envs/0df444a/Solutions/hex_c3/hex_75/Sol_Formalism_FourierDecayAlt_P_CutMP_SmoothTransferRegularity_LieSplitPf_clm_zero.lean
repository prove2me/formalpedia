-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.clm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:26:18.840638+00:00
-- url     : https://prove2.me/submissions/76902fd8-95ad-40ce-855b-5806d44f69b0

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Theorems.hex_48.hex_98.Thm_PI_exp_deriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
theorem _root_.solution (X : PI.Mx k r) (L : PI.Mx k r →L[ℝ] ℂ) (c : ℂ)
    (h : ∀ t : ℝ, L (NormedSpace.exp ((t : ℂ) • X)) = c) : L X = 0 := by
  have h1 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (PI.exp_deriv X)
  have h2 : HasDerivAt (fun t : ℝ => L (NormedSpace.exp ((t : ℂ) • X))) 0 0 := by
    have : (fun t : ℝ => L (NormedSpace.exp ((t : ℂ) • X))) = fun _ => c := funext h
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
