-- Prove2me | Theorems.hex_30.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p_one_mem_span_l_X_pow_l
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p_one_mem_span_l_X_pow_l
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:34:25.433728+00:00
-- url     : https://prove2.me/theorems/308aae1c-97f7-4c66-aef1-91c877108295
-- title:
--   Phi Data: p one mem span l X pow l
-- statement:
--   The Phi Data construction uses the p one mem span l X pow l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L100-L103

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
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
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p_one_mem_span_l_X_pow_l : P.p 1 ∈ Ideal.span {C (l : O), (X : O⟦X⟧) ^ l} := by sorry
