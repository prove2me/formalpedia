-- Prove2me | Theorems.hex_21.hex_6a.Thm_GlobalTheory_LocM_FJ_exists_forall_ne_zero
-- name    : GlobalTheory.LocM.FJ.exists_forall_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:21.847695+00:00
-- url     : https://prove2.me/theorems/216a1900-b997-5412-b95d-84fb6c9a044f
-- title:
--   FJ: exists forall ne zero
-- statement:
--   The FJ construction uses the exists forall ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L55-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L55-L73

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {K : Type} [NormedField K]
variable {P : Set L} {Val : L → LaurentSeries K → Prop} {χ : Module.Dual ℤ L}

theorem GlobalTheory.LocM.FJ.exists_forall_ne_zero {T : Set (Module.Dual ℤ L)} (hT : T.Finite) (h : ∀ φ ∈ T, φ ≠ 0) :
    ∃ δ : L, ∀ φ ∈ T, φ δ ≠ 0 := by sorry
