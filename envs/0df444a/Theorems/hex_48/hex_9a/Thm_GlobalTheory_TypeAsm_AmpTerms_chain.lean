-- Prove2me | Theorems.hex_48.hex_9a.Thm_GlobalTheory_TypeAsm_AmpTerms_chain
-- name    : GlobalTheory.TypeAsm.AmpTerms.chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:57.078958+00:00
-- url     : https://prove2.me/theorems/489a202a-efed-5a52-84be-60603f3deaf7
-- title:
--   Amp Terms: chain
-- statement:
--   The Amp Terms construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeBoundAtTermsOfLocalData.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeBoundAtTermsOfLocalData.lean#L49-L64

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_99.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeHsNormLeDegreeBoundRealPlaceStatement
import Definitions.hex_07.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeArithmetic
import Definitions.hex_30.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolPos
import Definitions.hex_ac.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteQuot
import Definitions.hex_19.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentCovolumeFiniteBoundedStatement
import Definitions.hex_22.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralStabiliserCovolumeLeIndexWeightStatement
import Definitions.hex_67.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeLeCovolumeLocalAmplitudesStatement
import Definitions.hex_e6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormGivesRealNormalFormStatement
import Definitions.hex_09.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetIntegralStabilizerExistsStatement
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapHypothesisOfLargenessConstantGeStatement
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProofStatement
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormNormsMinorsEqLabelProofStatement
import Definitions.hex_23.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProofStatement
import Definitions.hex_41.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalBoundProductOverPlacesLabelStatement
import Definitions.hex_7d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHyps
import Definitions.hex_f8.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsIdentityOfEqualFlags
import Definitions.hex_8b.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWin
import Definitions.hex_14.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeBoundAtTermsOfLocalData
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_fe.hex_b5.Thm_Formalism_L2_SG_Pf_WFL_CayPair_PB
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints GlobalTheory.TypeAsm
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.AmpTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TypeAsm.AmpTerms.chain {a V L w vol Pr om vk sd A0f PB G : ℝ} (ha : 0 ≤ a) (hV : 1 ≤ V * L) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hPr0 : 0 ≤ Pr) (hom : 0 ≤ om) (hvk : 0 ≤ vk)
    (hfact : a * V ≤ w * (vol * Pr)) (hvol : vol ≤ om * (vk * L)) (hPr : Pr ≤ sd * (A0f * PB))
    (hG : vk * L * L * A0f * PB ≤ G) (hsd : 0 ≤ sd) : a ≤ w * sd * G * om := by sorry
