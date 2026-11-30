-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.J_turn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:16.508137+00:00
-- url     : https://prove2.me/submissions/7106b4f2-1f41-4263-aecd-2520196102a6

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Theorems.hex_f9.hex_12.Thm_Formalism_MainNotions_S_Pv_Frames_besselIntg_turn
import Theorems.hex_80.hex_a2.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_J_eq_integral
import Theorems.hex_d3.hex_42.Thm_Formalism_MainNotions_S_Pv_Frames_map_thP_pairMeas
import Theorems.hex_80.hex_e1.Thm_Formalism_MainNotions_S_Pv_Frames_thE_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (L : LocBessel k r) (ka : ℝ) (hc : L.c = ((2 * ka : ℝ) : ℂ)) (f : Mx k r → (L.Wq →L[ℂ] L.Wp))
    (g : Mx k r) : (turnL L ka).J (turnF L ka f) g = L.J f (tT k r * g * tTi k r) := by
  rw [J_eq_integral, J_eq_integral]
  have hP : pairMeas (turnL L ka) = pairMeas L := rfl
  rw [hP]
  conv_lhs => rw [← map_thP_pairMeas L, ← thE_coe, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  rw [thE_coe]
  exact besselIntg_turn L ka hc f g p
end Formalism.MainNotions.S.Pv.Frames
