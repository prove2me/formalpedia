-- Prove2me | Theorems.hex_0c.hex_a9.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_det
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:08.029955+00:00
-- url     : https://prove2.me/theorems/0ca9df4d-5811-5f89-bafd-76b6f4d9bf11
-- title:
--   Level Point Coordinates: zfull det
-- statement:
--   The Level Point Coordinates construction uses the zfull det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean#L25-L30

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_dc.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMapApplyFirstBlock
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_det (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) : (zfull Z τ).det = Z.det * τ := by sorry
