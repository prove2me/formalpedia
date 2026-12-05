-- Prove2me | Theorems.hex_26.hex_ab.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_add__8ea151141307
-- name    : P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_add__8ea151141307
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:08.342527+00:00
-- url     : https://prove2.me/theorems/26ab979c-9817-582c-bcf1-e6b5f45f497e
-- title:
--   P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M add  8ea151141307: P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M add  8ea151141307
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M add  8ea151141307 construction uses the P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M add  8ea151141307 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L112-L113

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

theorem P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_add__8ea151141307 {a b : ℕ} (h : a = b) (M N : B.Mat k a) : D.castM h (M + N) = D.castM h M + D.castM h N := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LevelPointCoordinates».«castM_add'» := P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_add__8ea151141307
