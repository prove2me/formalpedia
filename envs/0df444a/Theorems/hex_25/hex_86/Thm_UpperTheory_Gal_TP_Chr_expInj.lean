-- Prove2me | Theorems.hex_25.hex_86.Thm_UpperTheory_Gal_TP_Chr_expInj
-- name    : UpperTheory.Gal.TP.Chr.expInj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:40:39.373323+00:00
-- url     : https://prove2.me/theorems/25863a38-de7d-5a9c-b780-5ea6a01209c8
-- title:
--   Chr: exp Inj
-- statement:
--   The Chr construction uses the exp Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/ExpInj.lean#L62-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/ExpInj.lean#L62-L123

import Mathlib
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_AbsFactsAlt
import Definitions.hex_37.hex_10.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_ExpInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdelicU
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TP UpperTheory.Gal.TP.Chr

theorem UpperTheory.Gal.TP.Chr.expInj : ExpInj := by sorry
