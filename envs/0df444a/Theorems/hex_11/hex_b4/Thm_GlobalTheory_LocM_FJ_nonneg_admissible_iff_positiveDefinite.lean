-- Prove2me | Theorems.hex_11.hex_b4.Thm_GlobalTheory_LocM_FJ_nonneg_admissible_iff_positiveDefinite
-- name    : GlobalTheory.LocM.FJ.nonneg_admissible_iff_positiveDefinite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:44.017994+00:00
-- url     : https://prove2.me/theorems/11b480f9-4c98-55f6-9e7a-1a46ad894a32
-- title:
--   FJ: nonneg admissible iff positive Definite
-- statement:
--   The FJ construction uses the nonneg admissible iff positive Definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L265-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L265-L270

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
variable {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ)
variable [Module (𝓞 E) X]
variable {H N}
omit [Module.Free ℤ X] [Module.Finite ℤ X]

theorem GlobalTheory.LocM.FJ.nonneg_admissible_iff_positiveDefinite (χ : Module.Dual ℤ (levelForms H N X)) : Nonneg (admitted H N X) χ ↔
    ∀ γ : levelForms H N X, (∀ y, y ≠ 0 → 0 < (γ : LinearMap.BilinForm ℤ X) y y) → 0 ≤ χ γ := by sorry
