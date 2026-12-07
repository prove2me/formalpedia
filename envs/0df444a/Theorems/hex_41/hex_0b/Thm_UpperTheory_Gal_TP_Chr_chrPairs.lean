-- Prove2me | Theorems.hex_41.hex_0b.Thm_UpperTheory_Gal_TP_Chr_chrPairs
-- name    : UpperTheory.Gal.TP.Chr.chrPairs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:56:21.41736+00:00
-- url     : https://prove2.me/theorems/410b6bf7-3ad7-573e-94da-870598673c03
-- title:
--   Chr: chr Pairs
-- statement:
--   The Chr construction uses the chr Pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/ChrPairsPf.lean#L26-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/ChrPairsPf.lean#L26-L92

import Mathlib
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_AbsFactsAlt
import Definitions.hex_95.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_TwoUpOKOf
import Definitions.hex_a3.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_ChrPairsPf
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

theorem UpperTheory.Gal.TP.Chr.chrPairs :
    UpperTheory.Gal.TP.Chr.ChrEx → UpperTheory.Gal.TP.Chr.TypVal → UpperTheory.Gal.TP.Sub.ChrPairs := by sorry
