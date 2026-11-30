-- Prove2me | Theorems.hex_3e.hex_91.Thm_GlobalTheory_characters_of_nearestPlane_of_short_integers
-- name    : GlobalTheory.characters_of_nearestPlane_of_short_integers
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:59:58.623063+00:00
-- url     : https://prove2.me/theorems/3e916ac6-4bea-5655-af35-2ad3611d39f0
-- title:
--   Global Theory: characters of nearest Plane of short integers
-- statement:
--   The Global Theory construction uses the characters of nearest Plane of short integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/CmCharactersOfNearestPlaneOfShortIntegers.lean#L12-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/CmCharactersOfNearestPlaneOfShortIntegers.lean#L12-L204

import Mathlib
import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_8c.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_InvBuild
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CmCharactersOfNearestPlaneOfShortIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open NumberField Complex ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.ChA
noncomputable section
set_option maxHeartbeats 1000000

theorem GlobalTheory.characters_of_nearestPlane_of_short_integers (hNP : Ext.NearestPlane)
    (hom : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
      ∃ ω : Fin (Module.finrank ℚ E) → 𝓞 E, LinearIndependent ℚ (fun j => (ω j : E)) ∧
        ∀ j (τ : E →+* ℂ), ‖τ (ω j : E)‖ ≤ omStar (E := E)) : CharStatement := by sorry
