-- Prove2me | Theorems.hex_42.hex_31.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_eq_zero_of_forall_pow_dvd
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.eq_zero_of_forall_pow_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:47.121731+00:00
-- url     : https://prove2.me/theorems/4231f478-782f-42ff-af13-a6f408085337
-- title:
--   Cont D: eq zero of forall pow dvd
-- statement:
--   The Cont D construction uses the eq zero of forall pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L51-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L51-L68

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.eq_zero_of_forall_pow_dvd {ϖ : O} (hϖ : Irreducible ϖ) (F : O⟦X⟧)
    (h : ∀ n : ℕ, C ϖ ^ n ∣ F) : F = 0 := by sorry
