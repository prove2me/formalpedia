-- Prove2me | Theorems.hex_18.hex_98.Thm_GlobalTheory_UnramifiedConj_exists_of_fixed
-- name    : GlobalTheory.UnramifiedConj.exists_of_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:42:12.361707+00:00
-- url     : https://prove2.me/theorems/18983f02-dd15-4575-a68c-d3994f8e9ec8
-- title:
--   Unramified Conj: exists of fixed
-- statement:
--   The Unramified Conj construction uses the exists of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeMapComapOfLeConjMaximalCmData.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeMapComapOfLeConjMaximalCmData.lean#L8-L24

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_96.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeMapComapOfLeConjMaximalCmData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramifiedConj

theorem GlobalTheory.UnramifiedConj.exists_of_fixed {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (hc : Formalism.BasicNotions.CMData F E) (y : 𝓞 E)
    (hy : RingOfIntegers.mapRingHom (starRingEnd E) y = y) :
    ∃ a : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) a = y := by sorry
