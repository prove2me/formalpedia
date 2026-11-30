-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.stabAct_phiP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:33:56.496458+00:00
-- url     : https://prove2.me/submissions/efdc5bae-bd8c-400c-8e1d-a04237651175

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
import Theorems.hex_a2.hex_4d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_inv
import Theorems.hex_38.hex_2c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (g a : Mx k r) (x : PairSp k r) :
    stabAct (cj k r κ τ g) (cj k r κ τ a) (phiP k r κ τ x) = phiP k r κ τ (stabAct g a x) := by
  obtain ⟨⟨h, n⟩, ⟨h', n'⟩⟩ := x
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · funext i j
    show (cj k r κ τ a * cj k r κ τ (Matrix.of n)) i j = cj k r κ τ (a * Matrix.of n) i j
    rw [cj_mul hκ hτ]
  · funext i j
    show ((cj k r κ τ g)⁻¹ * cj k r κ τ a * cj k r κ τ g * cj k r κ τ (Matrix.of n')) i j =
      cj k r κ τ (g⁻¹ * a * g * Matrix.of n') i j
    rw [cj_mul hκ hτ, cj_mul hκ hτ, cj_mul hκ hτ, cj_inv hκ hτ]
end Formalism.MainNotions.FrameBoundFromBesselTorus
