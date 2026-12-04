-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.zxH_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:35:20.17916+00:00
-- url     : https://prove2.me/submissions/dfbe88b6-7839-45e2-9451-0fb68bb833ca

import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Definitions.hex_8b.hex_83.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBSupp
import Definitions.hex_f4.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetLowW
import Theorems.hex_f3.hex_0c.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_det_lowW
import Theorems.hex_7f.hex_12.Thm_Formalism_FourierDecayAlt_P_CutHB_ptDiag_ne
import Theorems.hex_f1.hex_6f.Thm_Formalism_FourierDecayAlt_P_PBM_hMat_det_ne
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_73.hex_c8.Thm_Formalism_FourierDecayAlt_P_Ux10_det_lowW
import Theorems.hex_72.hex_03.Thm_Formalism_FourierDecayAlt_P_Ux3_det_lowW
import Theorems.hex_21.hex_c8.Thm_Formalism_FourierDecayAlt_P_Ux6_det_lowW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBQ
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem _root_.solution (h : C.LPt) (j : ℕ) (hh : D.IsLocPt h j) (v : XH h) :
    (zxH h j hh.2 v).det = (U.hMat (D.ptPerm h) (D.ptDiag h)).det := by
  have hH : (U.hMat (D.ptPerm h) (D.ptDiag h)).det ≠ 0 :=
    Formalism.FourierDecayAlt.P.PBM.hMat_det_ne _ _ (CutHB.ptDiag_ne hh)
  have hw : IsUnit (U.wP (D.ptPerm h)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    apply hH
    rw [U.hMat, Matrix.det_mul, h0, zero_mul]
  unfold zxH LeftFubiniLemmas.lhOf
  rw [Matrix.det_reindex_self, Matrix.det_mul, Matrix.det_conj hw, det_lowW, one_mul]
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
