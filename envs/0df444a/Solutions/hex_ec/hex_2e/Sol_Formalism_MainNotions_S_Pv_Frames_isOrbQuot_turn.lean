-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.isOrbQuot_turn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:52:47.709157+00:00
-- url     : https://prove2.me/submissions/3a043134-1eca-4294-8431-8f0703f97b4f

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Theorems.hex_32.hex_08.Thm_Formalism_MainNotions_S_Pv_Frames_thP_stabAct
import Theorems.hex_55.hex_4e.Thm_Formalism_MainNotions_S_Pv_Frames_cAE_coe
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
theorem _root_.solution (L : LocBessel k r) (ka : ℝ) {g : Mx k r} {μR : Measure (Mt k r)} {ν : Measure (PairSp k r)}
    (h : IsOrbQuot L g μR ν) : IsOrbQuot (turnL L ka) (tTi k r * g * tT k r) (μR.map (cA k r)) (ν.map (thP k r)) := by
  intro F hF
  have hP : pairMeas (turnL L ka) = pairMeas L := rfl
  calc ∫⁻ x, F x ∂pairMeas (turnL L ka) = ∫⁻ x, F x ∂((pairMeas L).map (thE k r)) := by
        rw [hP, thE_coe, map_thP_pairMeas]
    _ = ∫⁻ x, F (thE k r x) ∂pairMeas L := lintegral_map_equiv _ _
    _ = ∫⁻ x, (∫⁻ a, F (thE k r (stabAct g (Matrix.of a) x)) ∂μR) ∂ν :=
        h (fun x => F (thE k r x)) (hF.comp (thE k r).measurable)
    _ = ∫⁻ x, (∫⁻ a, F (stabAct (tTi k r * g * tT k r) (Matrix.of (cAE k r a)) (thE k r x)) ∂μR) ∂ν := by
        refine lintegral_congr fun x => lintegral_congr fun a => ?_
        rw [thE_coe, thP_stabAct, cAE_coe, of_cA]
    _ = ∫⁻ x, (∫⁻ a, F (stabAct (tTi k r * g * tT k r) (Matrix.of a) (thE k r x)) ∂(μR.map (cAE k r))) ∂ν := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_map_equiv]
    _ = ∫⁻ x, (∫⁻ a, F (stabAct (tTi k r * g * tT k r) (Matrix.of a) x) ∂(μR.map (cAE k r))) ∂(ν.map (thE k r)) :=
        (lintegral_map_equiv (fun x => ∫⁻ a, F (stabAct (tTi k r * g * tT k r) (Matrix.of a) x) ∂(μR.map (cAE k r)))
          (thE k r)).symm
    _ = _ := by rw [cAE_coe, thE_coe]
end Formalism.MainNotions.S.Pv.Frames
