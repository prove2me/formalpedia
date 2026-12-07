-- Prove2me | Theorems.hex_04.hex_53.Thm_P2M_UpperTheory_GalS_lgc_of_cut__alt_a7cf22afa360
-- name    : P2M_UpperTheory_GalS_lgc_of_cut__alt_a7cf22afa360
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:14.296254+00:00
-- url     : https://prove2.me/theorems/0453bf0a-9cde-5d62-abaa-90bb9ebf8e11
-- title:
--   P2 M Upper Theory Gal S lgc of cut  alt a7cf22afa360: P2 M Upper Theory Gal S lgc of cut  alt a7cf22afa360
-- statement:
--   The P2 M Upper Theory Gal S lgc of cut  alt a7cf22afa360 construction uses the P2 M Upper Theory Gal S lgc of cut  alt a7cf22afa360 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LgcOfCut.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LgcOfCut.lean#L12-L40

import Definitions.hex_b2.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_NonCriticalLocalParamOfFullDim
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_84.hex_6b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LgcOfCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open UpperTheory UpperTheory.GalS

theorem P2M_UpperTheory_GalS_lgc_of_cut__alt_a7cf22afa360 (D : D7) (hA : _root_.Formalism.MainNotions.SumRepresentations.AdmAAlt D) (hC : UpperTheory.GalC.CutRec D) : LGCN D := by sorry

alias «UpperTheory».«GalS».«lgc_of_cut'_alt» := P2M_UpperTheory_GalS_lgc_of_cut__alt_a7cf22afa360
