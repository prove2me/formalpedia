-- Prove2me | Theorems.hex_02.hex_a1.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_smul_block_three
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.smul_block_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:29:38.292058+00:00
-- url     : https://prove2.me/theorems/02a1b54f-f739-5970-949a-162244c88d5e
-- title:
--   Level Point Coordinates: smul block three
-- statement:
--   The Level Point Coordinates construction uses the smul block three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L102-L110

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
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.smul_block_three (c : ℂ) (A11 : Matrix (Fin j) (Fin j) ℂ) (A12 : Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ)
    (A13 : Matrix (Fin j) (Fin j) ℂ) (A21 : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ) (A22 : B.Mat k ρ)
    (A23 : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ) (A31 : Matrix (Fin j) (Fin j) ℂ)
    (A32 : Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ) (A33 : Matrix (Fin j) (Fin j) ℂ) :
    c • U.blk3 A11 A12 A13 A21 A22 A23 A31 A32 A33 =
      U.blk3 (c • A11) (c • A12) (c • A13) (c • A21) (c • A22) (c • A23) (c • A31) (c • A32) (c • A33) := by sorry
