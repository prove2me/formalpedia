-- Prove2me | Theorems.hex_19.hex_df.Thm_GlobalTheory_LocM_FJ_isExpansion_single
-- name    : GlobalTheory.LocM.FJ.isExpansion_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:35.759879+00:00
-- url     : https://prove2.me/theorems/19df1b27-bb05-5293-a905-962c01d0a43e
-- title:
--   FJ: is Expansion single
-- statement:
--   The FJ construction uses the is Expansion single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L173-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L173-L184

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

theorem GlobalTheory.LocM.FJ.isExpansion_single [DecidableEq (Module.Dual ℤ L)] {χ₀ : Module.Dual ℤ L} (h : Nonneg P χ₀) (a : K) :
    IsExpansion P (fun γ r => r = HahnSeries.single (χ₀ γ) a) (fun χ => if χ = χ₀ then a else 0) := by sorry
