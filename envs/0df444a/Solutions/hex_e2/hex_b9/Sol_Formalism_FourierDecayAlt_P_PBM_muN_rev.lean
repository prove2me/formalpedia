-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.muN_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:05:26.236701+00:00
-- url     : https://prove2.me/submissions/5bc4f68f-9801-47d5-a1d7-59d929818ac5

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Theorems.hex_a4.hex_5f.Thm_Formalism_FourierDecayAlt_P_PBM_upper_utInv
import Theorems.hex_c0.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBM_utInv_mp
import Theorems.hex_6f.hex_c7.Thm_Formalism_FourierDecayAlt_P_PBM_rn_inv
import Theorems.hex_1a.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBM_negRC_mp
import Theorems.hex_2d.hex_84.Thm_Formalism_FourierDecayAlt_P_PBM_leviElement_inv
import Theorems.hex_35.hex_e0.Thm_Formalism_FourierDecayAlt_P_PBM_psiF_meas
import Theorems.hex_82.hex_c5.Thm_Formalism_FourierDecayAlt_P_PBM_psiR_meas
import Theorems.hex_5c.hex_37.Thm_Formalism_FourierDecayAlt_P_PBM_muN_fwd
import Theorems.hex_bc.hex_b9.Thm_Formalism_FourierDecayAlt_P_B2x1_invM_meas
import Theorems.hex_8f.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_invM_meas
import Theorems.hex_27.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_RC
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_e9.hex_c5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_det_UT
import Theorems.hex_f8.hex_59.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_invM_meas
import Theorems.hex_bf.hex_ec.Thm_Formalism_FourierDecayAlt_P_haar_measure_inversion
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (j : ℕ) : D.muN k (j + 0) = ((U.muRC k j 0).prod (volume : Measure (G.UT j → ℂ))).map (psiR k j) := by
  have : SigmaFinite (U.muRC k j 0) := Dx2.SplitF.sf_RC j 0
  have hinv := Formalism.FourierDecayAlt.P.haar_measure_inversion k (j + 0) (Nset k (j + 0)) (D.muN k (j + 0))
    (Formalism.FourierDecayAlt.P.unipotent_radical_closed k (j + 0)) (Dx2.MN.haar (k := k) (j + 0))
  rw [← hinv, muN_fwd j, Measure.map_map (Formalism.FourierDecayAlt.P.TwoByOneBlock.invM_meas) (psiF_meas j)]
  have hmp : MeasurePreserving (fun p : U.RC k j 0 × (G.UT j → ℂ) => (-p.1, utInv j p.2))
      ((U.muRC k j 0).prod volume) ((U.muRC k j 0).prod volume) :=
    negRC_mp.prod (utInv_mp j)
  have e : (B2.invM ∘ psiF k j) = psiR k j ∘ (fun p : U.RC k j 0 × (G.UT j → ℂ) => (-p.1, utInv j p.2)) := by
    funext p
    have hu : IsUnit (G.upper p.2).det := by rw [StabilizerDisintegration.UC.det_UT (StabilizerDisintegration.UC.upper_mem _)]; exact isUnit_one
    show Matrix.of.symm ((Matrix.of (Matrix.of.symm (U.Rn k j 0 p.1 * U.muP k j 0 (G.upper p.2))))⁻¹) =
      Matrix.of.symm (U.muP k j 0 (G.upper (utInv j p.2)) * U.Rn k j 0 (-p.1))
    rw [show Matrix.of (Matrix.of.symm (U.Rn k j 0 p.1 * U.muP k j 0 (G.upper p.2))) =
      U.Rn k j 0 p.1 * U.muP k j 0 (G.upper p.2) from rfl, Matrix.mul_inv_rev, rn_inv, leviElement_inv _ hu, upper_utInv]
  rw [e, ← Measure.map_map (psiR_meas j) hmp.measurable, hmp.map_eq]
end Formalism.FourierDecayAlt.P.PBM
