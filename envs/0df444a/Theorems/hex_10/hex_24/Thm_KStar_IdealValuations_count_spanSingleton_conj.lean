-- Prove2me | Theorems.hex_10.hex_24.Thm_KStar_IdealValuations_count_spanSingleton_conj
-- name    : KStar.IdealValuations.count_spanSingleton_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:00.875147+00:00
-- url     : https://prove2.me/theorems/10240075-5da2-4659-a997-a6cc9ec4157b
-- title:
--   Ideal Valuations: count span Singleton conj
-- statement:
--   The Ideal Valuations construction uses the count span Singleton conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/ConjCount.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/ConjCount.lean#L42-L62

import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ResidueUnit
import Mathlib
import Definitions.hex_bf.hex_9c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ConjCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

theorem KStar.IdealValuations.count_spanSingleton_conj (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (complexConj K x)) =
      FractionalIdeal.count K (conjPrime v) (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) := by sorry
