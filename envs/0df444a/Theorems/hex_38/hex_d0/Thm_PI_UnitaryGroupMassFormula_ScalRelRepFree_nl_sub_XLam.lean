-- Prove2me | Theorems.hex_38.hex_d0.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_sub_XLam
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_sub_XLam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:26:07.616167+00:00
-- url     : https://prove2.me/theorems/38d08879-66df-4821-a4ec-1f2e6a632762
-- title:
--   Scal Rel Rep Free: nl sub XLam
-- statement:
--   The Scal Rel Rep Free construction uses the nl sub XLam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L229-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L229-L235

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T₀ : E} {G : LFlag S r T₀} {n : S.V ≃ₗ[E] S.V}

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_sub_XLam (hn : n ∈ NLam Λ G) {v : S.V} (hl : v ∈ Λ) (ho : v ∈ orth S (Xsp G)) :
    n v - v ∈ XLam Λ G := by sorry
