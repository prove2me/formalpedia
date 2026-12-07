-- Prove2me | Theorems.hex_2b.hex_53.Thm_UpperTheory_Lit_CharWD_exField
-- name    : UpperTheory.Lit.CharWD.exField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:47.100482+00:00
-- url     : https://prove2.me/theorems/2b53d5d7-3046-52c4-a115-9c44ca0d49dc
-- title:
--   Char WD: ex Field
-- statement:
--   The Char WD construction uses the ex Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/ExField.lean#L72-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/ExField.lean#L72-L114

import Definitions.hex_34.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbit
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootOfUnityFixedDvdWeilGroupDegree
import Definitions.hex_24.hex_50.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ExField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Lit.CharWD GlobalTheory.Published
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands

theorem UpperTheory.Lit.CharWD.exField :
    GlobalArtinReciprocity → ExField := by sorry
