-- Prove2me | Theorems.hex_10.hex_0c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_p1_pow_mem_span_C_pow_X_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p1_pow_mem_span_C_pow_X_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:07:59.318927+00:00
-- url     : https://prove2.me/theorems/100cc23a-eea4-4a02-af53-608b5bdfc44a
-- title:
--   Cont PA: p1 pow mem span C pow X pow
-- statement:
--   The Cont PA construction uses the p1 pow mem span C pow X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/P2PowMemSpanCUniformizerPowP1PowMulXPow.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/P2PowMemSpanCUniformizerPowP1PowMulXPow.lean#L15-L31

import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [hlp : Fact l.Prime] {p1 p2 e u α β : O⟦X⟧}

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p1_pow_mem_span_C_pow_X_pow (hp : p1 = C (l : O) * e + u * X ^ l) (m η : ℕ) :
    p1 ^ m ∈ Ideal.span {C (l : O) ^ (m + 1 - (η + l - 1) / l), (X : O⟦X⟧) ^ η} := by sorry
