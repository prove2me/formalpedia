-- Prove2me | Theorems.hex_29.hex_a0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_dvd_of_dvd_C_mul
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.dvd_of_dvd_C_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:05.977528+00:00
-- url     : https://prove2.me/theorems/29a0c2ef-7e25-4136-b5e6-2b08b52d2137
-- title:
--   Cont D: dvd of dvd C mul
-- statement:
--   The Cont D construction uses the dvd of dvd C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L84-L92

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.dvd_of_dvd_C_mul {ϖ : O} (hϖ : Irreducible ϖ) {g : O⟦X⟧} (hg : ¬ C ϖ ∣ g) (N : ℕ)
    (F : O⟦X⟧) (h : g ^ N ∣ C ϖ * F) : g ^ N ∣ F := by sorry
