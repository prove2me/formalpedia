-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.prod_tF_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:14.860001+00:00
-- url     : https://prove2.me/submissions/c58c94f1-9f9d-4d4e-b279-f7cb0c3b33cf

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Theorems.hex_2b.hex_9c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_prod_range_tF_sq
import Theorems.hex_83.hex_b9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two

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
theorem _root_.solution : ∏ a : Fin (r + 1), tF r κ τ a ^ 4 = τ ^ (4 * (r + 1)) * κ ^ (2 * r * (r + 1)) := by
  rw [Fin.prod_univ_eq_prod_range (fun a => tF r κ τ a ^ 4)]
  have : ∏ a ∈ range (r + 1), tF r κ τ a ^ 4 = (∏ a ∈ range (r + 1), tF r κ τ a ^ 2) ^ 2 := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun a _ => by ring
  rw [this, prod_range_tF_sq, sum_range_sub_mul_two]; ring
end Formalism.MainNotions.FrameBoundFromBesselTorus
