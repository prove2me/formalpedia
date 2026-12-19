-- Prove2me | Theorems.hex_38.hex_71.Thm_UpperTheory_V_Z_Kato_Joint_admissibleFunctional_of_projection
-- name    : UpperTheory.V.Z.Kato.Joint.admissibleFunctional_of_projection
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:57:51.660789+00:00
-- url     : https://prove2.me/theorems/38716153-9c20-51e1-a44e-776f3d46cce1
-- title:
--   Joint: admissible Functional of projection
-- statement:
--   The Joint construction uses the admissible Functional of projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/AdmissibleFunctionalOfProjection.lean#L36-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/AdmissibleFunctionalOfProjection.lean#L36-L112

import Definitions.hex_44.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_LamEig2
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSetStatement
import Definitions.hex_ab.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_AdmissibleFunctionalOfProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Kato.Joint
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois GlobalTheory.K4 GlobalTheory.LambdaValuationPowers
open scoped Matrix MatrixGroups TensorProduct

theorem UpperTheory.V.Z.Kato.Joint.admissibleFunctional_of_projection :
    UpperTheory.V.Z.Kato.Joint.AdmOf2 := by sorry
