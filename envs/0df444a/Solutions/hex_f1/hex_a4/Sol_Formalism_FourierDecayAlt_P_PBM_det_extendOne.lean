-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.det_extendOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:51:16.741125+00:00
-- url     : https://prove2.me/submissions/b07971f1-0cfb-4995-9b4c-91a4d034b4a6

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}
attribute [local instance] uniqueFinZeroSucc
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (Z : Matrix (Fin j) (Fin j) ℂ) (ζ : ℂ) :
    (Matrix.reindex (Ux3.eC j 0) (Ux3.eC j 0) (Matrix.fromBlocks Z 0 0 (Matrix.of fun (_ _ : Fin (0 + 1)) => ζ))).det =
      Z.det * ζ := by
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_unique (Matrix.of fun (_ _ : Fin (0 + 1)) => ζ)]
  rfl
end Formalism.FourierDecayAlt.P.PBM
