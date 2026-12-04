-- Prove2me | Theorems.hex_47.hex_ff.Thm_P2M_Formalism_FourierDecayAlt_P_LastBlockContinuity_ptSize_toStd__641dcdb7cda6
-- name    : P2M_Formalism_FourierDecayAlt_P_LastBlockContinuity_ptSize_toStd__641dcdb7cda6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:15.530635+00:00
-- url     : https://prove2.me/theorems/47ff02ee-08ee-5106-a7ce-06082b6eac19
-- title:
--   P2 M Formalism Fourier Decay Alt P Last Block Continuity pt Size to Std  641dcdb7cda6: P2 M Formalism Fourier Decay Alt P Last Block Continuity pt Size to Std  641dcdb7cda6
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Last Block Continuity pt Size to Std  641dcdb7cda6 construction uses the P2 M Formalism Fourier Decay Alt P Last Block Continuity pt Size to Std  641dcdb7cda6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelFormsJointContinuity.lean#L300-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelFormsJointContinuity.lean#L300-L305

import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_3d.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CcCoefMMono
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_a5.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectNonneg
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_23.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCutInside
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBE NumberField

theorem P2M_Formalism_FourierDecayAlt_P_LastBlockContinuity_ptSize_toStd__641dcdb7cda6 (r : ℕ) (g : ℝ) : ∀ (b : ℕ) (P : C.LPt), D.ptSize (D.toStd r g b P) = D.ptSize P
  := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LastBlockContinuity».«ptSize_toStd'» := P2M_Formalism_FourierDecayAlt_P_LastBlockContinuity_ptSize_toStd__641dcdb7cda6
