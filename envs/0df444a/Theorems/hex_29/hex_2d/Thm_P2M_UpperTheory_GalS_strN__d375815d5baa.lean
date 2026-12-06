-- Prove2me | Theorems.hex_29.hex_2d.Thm_P2M_UpperTheory_GalS_strN__d375815d5baa
-- name    : P2M_UpperTheory_GalS_strN__d375815d5baa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:12:27.346007+00:00
-- url     : https://prove2.me/theorems/292d8c88-cd88-5752-badf-2bff7bb17827
-- title:
--   P2 M Upper Theory Gal S str N  d375815d5baa: P2 M Upper Theory Gal S str N  d375815d5baa
-- statement:
--   The P2 M Upper Theory Gal S str N  d375815d5baa construction uses the P2 M Upper Theory Gal S str N  d375815d5baa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TrivialLocalCondition.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TrivialLocalCondition.lean#L78-L79

import Definitions.hex_4b.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_HeckeCharacterEqualityOfRealisation
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Theorems.hex_b3.hex_39.Thm_P2M_UpperTheory_GalN_strN__3723faca06b1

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

theorem P2M_UpperTheory_GalS_strN__d375815d5baa {D : D7} {i : D.nd.Loc} {p : Part D.naut.CG} {R : G D.host.E D.nd.Om →* GL (Fin p.a) (Qbar (D.nd.l i))}
    (h : IsStringRepN D i p R) : IsStringRepN D i p R := by sorry

alias «UpperTheory».«GalS».«strN'» := P2M_UpperTheory_GalS_strN__d375815d5baa
