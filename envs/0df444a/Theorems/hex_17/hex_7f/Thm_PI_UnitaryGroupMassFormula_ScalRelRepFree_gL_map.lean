-- Prove2me | Theorems.hex_17.hex_7f.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_gL_map
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.gL_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:58:01.450938+00:00
-- url     : https://prove2.me/theorems/177f6ca4-6fae-53b6-82d0-963b1d33d914
-- title:
--   Scal Rel Rep Free: g L map
-- statement:
--   The Scal Rel Rep Free construction uses the g L map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L92-L98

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
variable {Λ : Submodule (𝓞 E) S.V}

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.gL_map (φ : S.V →ₗ[E] S.V) (hφ : ∀ v ∈ Λ, φ v ∈ Λ) (g : ℕ) {v : S.V}
    (hv : v ∈ Ideal.span {(g : 𝓞 E)} • Λ) : φ v ∈ Ideal.span {(g : 𝓞 E)} • Λ := by sorry
