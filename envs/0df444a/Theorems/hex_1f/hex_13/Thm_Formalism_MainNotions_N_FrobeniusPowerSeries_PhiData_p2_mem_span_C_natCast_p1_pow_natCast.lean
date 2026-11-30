-- Prove2me | Theorems.hex_1f.hex_13.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p2_mem_span_C_natCast_p1_pow_natCast
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p2_mem_span_C_natCast_p1_pow_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:39:25.741367+00:00
-- url     : https://prove2.me/theorems/1f136242-4ddd-43f1-9d7d-2ee831884a04
-- title:
--   Phi Data: p2 mem span C nat Cast p1 pow nat Cast
-- statement:
--   The Phi Data construction uses the p2 mem span C nat Cast p1 pow nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L104-L107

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.p2_mem_span_C_natCast_p1_pow_natCast : P.p 2 ∈ Ideal.span {C (l : O), P.p 1 ^ l} := by sorry
