-- Prove2me | Theorems.hex_1f.hex_ec.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_constant_le_rpow_of_three_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.constant_le_rpow_of_three_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:21:58.10897+00:00
-- url     : https://prove2.me/theorems/1fec2bbc-93cc-4771-af55-03d733c64881
-- title:
--   Phi Data: constant le rpow of three le
-- statement:
--   The Phi Data construction uses the constant le rpow of three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L235-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L235-L326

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
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.constant_le_rpow_of_three_le (B y : ℕ) (hB : 1 ≤ B) (hy : 1 ≤ y) :
    cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y) ≠ ⊤ ∧
    ((cont ϖ ((X : O⟦X⟧) ^ B) (P.p 1 ^ y)).toNat : ℝ) ≤
      eO (O := O) l * max 0 ((y : ℝ) - B / l + 2 + Real.logb l y) := by sorry
