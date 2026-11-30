-- Prove2me | Theorems.hex_00.hex_7e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_span_C_l_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.span_C_l_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:08.7682+00:00
-- url     : https://prove2.me/theorems/007e53e1-4022-457d-9d89-6f7ad0f96a95
-- title:
--   Frobenius Power Series: span C l pow
-- statement:
--   The Frobenius Power Series construction uses the span C l pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L34-L39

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.span_C_l_pow {ϖ : O} (hϖ : Irreducible ϖ) (hl0 : (l : O) ≠ 0) (s : ℕ) :
    Ideal.span {(C (l : O) : O⟦X⟧) ^ s} = Ideal.span {C ϖ ^ (eO (O := O) l * s)} := by sorry
