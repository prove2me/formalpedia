-- Prove2me | Theorems.hex_3c.hex_ee.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_mul
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:31:49.749986+00:00
-- url     : https://prove2.me/theorems/3cee47db-41b5-5205-a758-7807412fbc07
-- title:
--   Level Point Coordinates: zfull mul
-- statement:
--   The Level Point Coordinates construction uses the zfull mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L27-L35

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_mul (Z W : Matrix (Fin j) (Fin j) ℂ) (τ σ : ℂ) :
    zfull Z τ * zfull W σ = zfull (Z * W) (τ * σ) := by sorry
