-- Prove2me | solution 1 for Formalism.L2.S.Pv.AmpNZTie.jNorm2_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:56.0318+00:00
-- url     : https://prove2.me/submissions/1260fc6a-519c-45a3-8164-928d212677dc

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7c.hex_de.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_J_trD
import Theorems.hex_d9.hex_08.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_Tz_smul
import Theorems.hex_20.hex_b7.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_bigCell_cj
import Theorems.hex_98.hex_e4.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_jNorm2_tr
import Theorems.hex_50.hex_03.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_secTr_sBig
import Theorems.hex_a2.hex_7e.Thm_Formalism_MainNotions_S_Pv_Frames_jNorm2_turn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpNZTie
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.S.Pv.Frames Formalism.MainNotions.S.Pv.LemmaJ
variable {k r : ℕ}
namespace Formalism.L2.S.Pv.AmpNZTie
theorem _root_.solution (L : LocBessel k r) (ka : ℝ) (hka : 0 < ka) (hc : L.c = ((2 * ka : ℝ) : ℂ)) (hk2 : 2 ≤ k)
    (f : Mx k r → (L.Wq →L[ℂ] L.Wp)) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hsec : IsSection k r L.z L.z' μsec) :
    jNorm2 (stdL L ka hka) (stdF L ka f) (secTr 1 μsec) =
      ENNReal.ofReal (jacBig r ka⁻¹ 1 * wBig k r ka⁻¹ 1 * ‖(1 : ℂ)‖ ^ 2) * jNorm2 L f μsec := by
  have hκ : 0 < ka⁻¹ := inv_pos.2 hka
  have hτ : (0 : ℝ) < 1 := one_pos
  have e1 : Tz k r (stdL L ka hka).z = (1 : ℝ) ^ 2 * Tz k r (turnL L ka).z := Tz_smul _ _
  have e2 : Tz k r (stdL L ka hka).z' = (1 : ℝ) ^ 2 * Tz k r (turnL L ka).z' := Tz_smul _ _
  rw [← jNorm2_turn L ka hc f μsec]
  refine jNorm2_tr hκ hτ (turnL L ka) (stdL L ka hka) e1 e2 (turnF L ka f) (stdF L ka f) μsec (secTr 1 μsec) 1 hk2
    fun p hp hζ => ?_
  rw [secTr_sBig hτ]
  have hb : bigCell k r (sBig r ka⁻¹ 1 p).1 (μsec p.2) = cj k r ka⁻¹ 1 (bigCell k r p.1 (μsec p.2)) := by
    rw [bigCell_cj hκ hτ]; rfl
  rw [hb]
  show @hsNormSq L.Wp L.Wq _ _ _ _ _ ((stdL L ka hka).J (stdF L ka f) (cj k r ka⁻¹ 1 (bigCell k r p.1 (μsec p.2)))) = _
  rw [J_trD hκ hτ (turnL L ka)]
  have hfe : (fun x => stdF L ka f (cj k r ka⁻¹ 1 x)) = turnF L ka f := by
    funext x; show turnF L ka f (cjI k r ka⁻¹ 1 (cj k r ka⁻¹ 1 x)) = _; rw [cjI_cj hκ hτ]
  rw [hfe, norm_one, one_pow, one_mul]
end Formalism.L2.S.Pv.AmpNZTie
