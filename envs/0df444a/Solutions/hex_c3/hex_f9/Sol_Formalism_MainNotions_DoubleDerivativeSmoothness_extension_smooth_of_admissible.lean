-- Prove2me | solution 1 for Formalism.MainNotions.DoubleDerivativeSmoothness.extension_smooth_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:41.161867+00:00
-- url     : https://prove2.me/submissions/51df9801-875a-4c3c-80cc-94cb40ef190f

import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DoubleDerivativeSmoothness
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄
namespace Formalism.MainNotions.DoubleDerivativeSmoothness
theorem _root_.solution (D : D7) (Ch Cg Cq : ℝ) (h : adm22 D Ch Cg Cq) : ExtSm D Ch Cg Cq := by
  intro L lam0 μ ka b κ H _ _ _ σ μG νq νq' w0 hN hσ _ hG hq hq'
  have h' := h L lam0 μ ka b κ H σ μG νq νq' hN hσ hG hq hq'
  exact ⟨fun _ => h'.1, fun _ => h'.2⟩
end Formalism.MainNotions.DoubleDerivativeSmoothness
