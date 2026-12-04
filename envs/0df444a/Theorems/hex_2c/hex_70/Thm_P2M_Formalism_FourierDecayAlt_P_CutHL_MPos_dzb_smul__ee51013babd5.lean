-- Prove2me | Theorems.hex_2c.hex_70.Thm_P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_smul__ee51013babd5
-- name    : P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_smul__ee51013babd5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:56:02.039931+00:00
-- url     : https://prove2.me/theorems/2c70761c-a71e-58f5-aaff-c47bb1854781
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut HL MPos dzb smul  ee51013babd5: P2 M Formalism Fourier Decay Alt P Cut HL MPos dzb smul  ee51013babd5
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut HL MPos dzb smul  ee51013babd5 construction uses the P2 M Formalism Fourier Decay Alt P Cut HL MPos dzb smul  ee51013babd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusPosOfParts.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusPosOfParts.lean#L24-L30

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusPosOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL Formalism.FourierDecayAlt.P.CutHL.MPos
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.Qx5
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_smul__ee51013babd5 (c : ℂ) (f : ℂ → E) (τ : ℂ) : PBP.dzb (fun s => c • f s) τ = c • PBP.dzb f τ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutHL».«MPos».«dzb_smul'» := P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_smul__ee51013babd5
