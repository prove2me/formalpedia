-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLC.inv_mulVec_of_fixed_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:05:16.296064+00:00
-- url     : https://prove2.me/submissions/5744d4df-817a-4e23-ac28-ae862ff3c15c

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_54.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmpCofLPd
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLC
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLC
theorem _root_.solution {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) (hM : IsUnit M.det)
    (hG : IsUnit (W * M).det) (hW : W *ᵥ z = z) : (W * M)⁻¹ *ᵥ z = M⁻¹ *ᵥ z := by
  have hWd : IsUnit W.det := by
    rw [Matrix.det_mul] at hG
    exact isUnit_of_mul_isUnit_left hG
  rw [Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec]
  congr 1
  conv_lhs => rw [← hW]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hWd, Matrix.one_mulVec]
end Formalism.FourierDecayAlt.P.TLC
