-- Prove2me | Theorems.hex_04.hex_ba.Thm_GlobalTheory_LabPin_frameRed_exists
-- name    : GlobalTheory.LabPin.frameRed_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:23:35.898127+00:00
-- url     : https://prove2.me/theorems/04ba2d9b-3207-5758-a5cf-75fd8781a377
-- title:
--   Lab Pin: frame Red exists
-- statement:
--   The Lab Pin construction uses the frame Red exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMaximalCompactReductionStandardFrame.lean#L17-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMaximalCompactReductionStandardFrame.lean#L17-L49

import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_ca.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsIdentificationFstEqOneOfFiniteAdelicStatement
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedTypePrimePlacesChoiceOnePerConjugatePairStatement
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReducedMatrixOfActsAsDegreeOnePrimeFrameStatement
import Definitions.hex_65.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlaceStatement
import Definitions.hex_83.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitPlaceEqOfPlaceEqStatement
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFixedPlaceConjugatorLiftsActByReductionsStatement
import Definitions.hex_b4.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMaximalCompactReductionStandardFrame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
open GlobalTheory GlobalTheory.LabPin

theorem GlobalTheory.LabPin.frameRed_exists : ∀ (D : D7) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (t : Formalism.L2.Theta.GA D (D.sp.Y 0)) (PY : RowPsi (Yc D 0) D.R.r) (hF : D.host.F = maximalRealSubfield D.host.E), StdPsi hF PY → (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∃ c red, FrameRed X h t PY c red := by sorry
