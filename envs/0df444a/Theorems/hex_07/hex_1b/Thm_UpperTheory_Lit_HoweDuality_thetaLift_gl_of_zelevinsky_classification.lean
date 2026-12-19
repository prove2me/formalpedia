-- Prove2me | Theorems.hex_07.hex_1b.Thm_UpperTheory_Lit_HoweDuality_thetaLift_gl_of_zelevinsky_classification
-- name    : UpperTheory.Lit.HoweDuality.thetaLift_gl_of_zelevinsky_classification
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T08:34:22.450381+00:00
-- url     : https://prove2.me/theorems/071bc74b-5c42-5576-988b-b2ecd3e3db13
-- title:
--   Howe Duality: theta Lift gl of zelevinsky classification
-- statement:
--   The Howe Duality construction uses the theta Lift gl of zelevinsky classification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaLiftGlOfZelevinskyClassification.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaLiftGlOfZelevinskyClassification.lean#L9-L13

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_ff.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MingZel
import Definitions.hex_0b.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftGeneralLinearStatement
import Definitions.hex_8d.hex_61.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftGlOfZelevinskyClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.Published ValuativeRel PositivityTheory.Tls2.Ming3 PositivityTheory.Rg.Ming
open scoped TensorProduct
open UpperTheory UpperTheory.Lit UpperTheory.Lit.HoweDuality

theorem UpperTheory.Lit.HoweDuality.thetaLift_gl_of_zelevinsky_classification (hZ : ZelevinskyPolynomialRing) : _root_.GlobalTheory.ThetaLiftGL.ThetaLiftGeneralLinearStatement := by sorry
