-- Prove2me | Theorems.hex_3b.hex_f2.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_upper_minor_of_level_point
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.upper_minor_of_level_point
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:22:45.142703+00:00
-- url     : https://prove2.me/theorems/3bf2cca0-6923-5c8a-9852-6f8f88ce777e
-- title:
--   Level Point Coordinates: upper minor of level point
-- statement:
--   The Level Point Coordinates construction uses the upper minor of level point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean#L44-L59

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
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.upper_minor_of_level_point (hj : j + 1 ≤ r) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
    (a' : Fin r) (q : Fin (2 * r + k + 1)) (ha' : a'.val < j + 1) :
    PBG.xi0 (x0 k r j hj Z τ γ) a' q =
      if hq : q.val < j + 1 then zfull Z τ ⟨a'.val, ha'⟩ ⟨q.val, hq⟩ else 0 := by sorry
