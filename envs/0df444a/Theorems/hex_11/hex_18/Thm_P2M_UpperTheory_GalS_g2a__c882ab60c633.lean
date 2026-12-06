-- Prove2me | Theorems.hex_11.hex_18.Thm_P2M_UpperTheory_GalS_g2a__c882ab60c633
-- name    : P2M_UpperTheory_GalS_g2a__c882ab60c633
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:55:40.972526+00:00
-- url     : https://prove2.me/theorems/111897f9-3fc6-553b-88e9-09e86c2e759c
-- title:
--   P2 M Upper Theory Gal S g2a  c882ab60c633: P2 M Upper Theory Gal S g2a  c882ab60c633
-- statement:
--   The P2 M Upper Theory Gal S g2a  c882ab60c633 construction uses the P2 M Upper Theory Gal S g2a  c882ab60c633 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TrivialLocalCondition.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TrivialLocalCondition.lean#L86-L87

import Definitions.hex_4b.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_HeckeCharacterEqualityOfRealisation
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
open UpperTheory.GalN (RelA)

theorem P2M_UpperTheory_GalS_g2a__c882ab60c633 {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N} {i : N.Loc}
    {r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i))} (h : G2a N A i r) : G2a N A i r := by sorry

alias «UpperTheory».«GalS».«g2a'» := P2M_UpperTheory_GalS_g2a__c882ab60c633
