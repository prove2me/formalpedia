-- Prove2me | Theorems.hex_13.hex_70.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_cancel_unif
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_cancel_unif
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:02.087557+00:00
-- url     : https://prove2.me/theorems/1370844e-dec1-44d3-8c3a-e95cb6fa71ab
-- title:
--   Frobenius Power Series: Cont M cancel unif
-- statement:
--   The Frobenius Power Series construction uses the Cont M cancel unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L32-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L32-L57

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_cancel_unif {ϖ : O} (hϖ : Irreducible ϖ) {G : O⟦X⟧} (hG : IsDist G) (k : ℕ) :
    ∀ {x a : O⟦X⟧}, C ϖ ^ k * x = a * G → G ∣ x := by sorry
