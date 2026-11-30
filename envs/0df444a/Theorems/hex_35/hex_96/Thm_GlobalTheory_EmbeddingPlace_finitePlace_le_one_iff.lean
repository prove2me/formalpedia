-- Prove2me | Theorems.hex_35.hex_96.Thm_GlobalTheory_EmbeddingPlace_finitePlace_le_one_iff
-- name    : GlobalTheory.EmbeddingPlace.finitePlace_le_one_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:33:32.00787+00:00
-- url     : https://prove2.me/theorems/35965d13-3d0b-59f2-8d84-6314fc0e4d8a
-- title:
--   Embedding Place: finite Place le one iff
-- statement:
--   The Embedding Place construction uses the finite Place le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPlaceOfValuationRing.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPlaceOfValuationRing.lean#L9-L13

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceOfValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.EmbeddingPlace
open NumberField IsDedekindDomain

theorem GlobalTheory.EmbeddingPlace.finitePlace_le_one_iff {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    FinitePlace.mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by sorry
