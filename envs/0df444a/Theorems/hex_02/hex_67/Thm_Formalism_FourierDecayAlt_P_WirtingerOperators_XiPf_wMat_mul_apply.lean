-- Prove2me | Theorems.hex_02.hex_67.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_wMat_mul_apply
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.XiPf.wMat_mul_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:44:44.880875+00:00
-- url     : https://prove2.me/theorems/0267cd3d-5191-52d1-a013-639beecde573
-- title:
--   Xi Pf: w Mat mul apply
-- statement:
--   The Xi Pf construction uses the w Mat mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointEntryContDiffOn.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointEntryContDiffOn.lean#L40-L42

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_21.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointEntryContDiffOn
import Theorems.hex_34.hex_1c.Thm_Formalism_FourierDecayAlt_P_G2_wMat_mul_apply
import Theorems.hex_a1.hex_c3.Thm_Formalism_FourierDecayAlt_P_G5_wMat_mul_apply
import Theorems.hex_c5.hex_39.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_wMat_mul_apply
import Theorems.hex_93.hex_28.Thm_Formalism_FourierDecayAlt_P_Ux2_wMat_mul_apply
import Theorems.hex_0a.hex_87.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.XiPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.XiPf.wMat_mul_apply {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℂ) (i : Fin d) (c : Fin n) :
    (G.wMat d * M) i c = M i.rev c := by sorry
