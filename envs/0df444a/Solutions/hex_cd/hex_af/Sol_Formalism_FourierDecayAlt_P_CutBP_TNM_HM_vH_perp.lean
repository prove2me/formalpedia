-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.HM.vH_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:12:47.754964+00:00
-- url     : https://prove2.me/submissions/dc4b5cda-322e-4b82-ba4a-d59c282a0524

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
import Theorems.hex_5f.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_HM_pW_perp
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_smul_left
import Theorems.hex_16.hex_20.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_sub_left
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM Formalism.FourierDecayAlt.P.CutBP.TNM.HM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P5.HerB
noncomputable section
variable {k r : ℕ}
variable {k r : ℕ} {z e : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM.HM
theorem _root_.solution (hzz : herm (Hpk k r) z z ≠ 0) (hez : herm (Hpk k r) e z = 0) (u : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (vH k r z e u) z = 0 := by
  unfold vH
  rw [hb_sub_left, hb_smul_left, pW_perp hzz, hez, mul_zero, sub_zero]
end Formalism.FourierDecayAlt.P.CutBP.TNM.HM
