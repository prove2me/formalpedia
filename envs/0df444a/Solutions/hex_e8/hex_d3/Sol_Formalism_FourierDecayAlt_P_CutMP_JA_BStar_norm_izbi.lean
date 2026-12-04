-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.norm_izbi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:39.45533+00:00
-- url     : https://prove2.me/submissions/e983a9ec-6785-44aa-a8d4-c3072887e980

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_2b.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cjD
import Theorems.hex_e7.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_izi
import Theorems.hex_46.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm_izi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
variable {P}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (hTT : 0 < P.TT) (q : Qp P.r P.TT) :
    ‖evD P q ((DQ P).inv ((DQ P).x M.vzb))‖ ≤ (Real.sqrt P.TT)⁻¹ := by
  rw [← cjD_izi hTT.le, evD_cjD, Complex.norm_conj]; exact norm_izi hTT q
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
