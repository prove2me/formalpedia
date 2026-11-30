-- Prove2me | Theorems.hex_13.hex_3e.Thm_Formalism_FourierDecayAlt_P_PBM_zhat_mMap
-- name    : Formalism.FourierDecayAlt.P.PBM.zhat_mMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:49:30.720855+00:00
-- url     : https://prove2.me/theorems/133e7210-1abb-51af-a53a-5ab416dd3bdb
-- title:
--   PBM: zhat m Map
-- statement:
--   The PBM construction uses the zhat m Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L52-L61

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

theorem Formalism.FourierDecayAlt.P.PBM.zhat_mMap (z z' : Fin (2 * (j + 0) + k + 1) → ℂ) (hz : inWb k (j + 0) z) (hz' : inWb k (j + 0) z')
    (Z : Matrix (Fin j) (Fin j) ℂ) (γ0 : B.Mat k 0) :
    Zhat k (j + 0) z z' (mMap k j 0 Z γ0) =
      Matrix.reindex (Ux3.eC j 0) (Ux3.eC j 0)
        (Matrix.fromBlocks Z 0 0 (Zhat k 0 (lowV k j 0 z) (lowV k j 0 z') γ0)) := by sorry
