-- Prove2me | Theorems.hex_33.hex_0c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_c3b
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.c3b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:20.374812+00:00
-- url     : https://prove2.me/theorems/330ccf9e-227c-595c-964c-42816e8f2172
-- title:
--   Phi Data: c3b
-- statement:
--   The Phi Data construction uses the c3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L430-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L430-L433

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.c3b (w B η : ℕ) (hBη : 1 ≤ B ∨ 1 ≤ η) (k : ℕ)
    (hk : k ≤ ⌈(eO (O := O) l : ℝ) * ((w : ℝ) - B / l - η / (l : ℝ) ^ 2)⌉₊) :
    P.p 2 ^ w ∈ Ideal.span {C ϖ ^ k, P.p 1 ^ B * (X : O⟦X⟧) ^ η} := by sorry
