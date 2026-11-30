-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.dKer_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:49:40.050054+00:00
-- url     : https://prove2.me/submissions/59808487-6cd2-49e1-9ff0-1db6e65858f1

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution {Z : Matrix (Fin n) (Fin n) ℂ} {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hΦc : HasCompactSupport Φ) : HasCompactSupport (dKer Z Φ) := by
  refine (hΦc.fderiv ℝ).mono ?_
  intro m hm h0
  apply hm
  show fderiv ℝ Φ m (-Z * m) = 0
  rw [h0]
  rfl
end Formalism.IndefR.SchurOrthogonalityAlt
