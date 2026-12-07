-- Prove2me | Theorems.hex_3c.hex_ec.Thm_UpperTheory_Gal_TP_Chr_readEx
-- name    : UpperTheory.Gal.TP.Chr.readEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:05.508375+00:00
-- url     : https://prove2.me/theorems/3cec8369-156f-57f7-a5e9-69e68190d5d8
-- title:
--   Chr: read Ex
-- statement:
--   The Chr construction uses the read Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/ReadEx.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/ReadEx.lean#L9-L35

import Mathlib
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_AbsFactsAlt
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_5d.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_ReadEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Host Formalism.ConjugateSelfDual Neutral.B1 ReciprocityTheory.Gal
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.Gal.TP.Chr
set_option maxHeartbeats 400000

theorem UpperTheory.Gal.TP.Chr.readEx :
    UpperTheory.Gal.TP.Chr.ReadEx := by sorry
