-- Prove2me | Theorems.hex_44.hex_89.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_map_C_unif
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_map_C_unif
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:04.869211+00:00
-- url     : https://prove2.me/theorems/44896d6d-37c2-41eb-8f8e-4a6559cd7d99
-- title:
--   Frobenius Power Series: Cont M map C unif
-- statement:
--   The Frobenius Power Series construction uses the Cont M map C unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L28-L30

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_map_C_unif {ϖ : O} (hϖ : Irreducible ϖ) :
    (C ϖ : O⟦X⟧).map (IsLocalRing.residue O) = 0 := by sorry
