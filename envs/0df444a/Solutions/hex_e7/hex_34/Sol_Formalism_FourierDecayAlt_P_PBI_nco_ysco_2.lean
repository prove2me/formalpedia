-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.nco_ysco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:10:46.727611+00:00
-- url     : https://prove2.me/submissions/87983aca-0812-48a7-9ba1-a39d71df125f

import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Theorems.hex_ce.hex_de.Thm_Formalism_FourierDecayAlt_P_PBI_pco_ysco
import Theorems.hex_5a.hex_9d.Thm_Formalism_FourierDecayAlt_P_PBI_hco_smul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (e : Fin r) :
    hco T' (nco T T' Zm) (ysco T T' Zm e) = 0 := by
  rw [nco, hco_smul_left, pco_ysco T T' Zm hT hT' hdet hG, mul_zero]
end Formalism.FourierDecayAlt.P.PBI
