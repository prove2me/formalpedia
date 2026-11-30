-- Prove2me | Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
-- name    : Formalism.IndefR.Lift.IsBu.unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:40:36.537705+00:00
-- url     : https://prove2.me/theorems/20f59aea-3de7-5428-a167-264e33ee688e
-- title:
--   Is Bu: unique
-- statement:
--   The Is Bu construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/OrthogonalComplementCharacterisation.lean#L242-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/OrthogonalComplementCharacterisation.lean#L242-L247

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Lift
variable {M N Mu : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem Formalism.IndefR.Lift.IsBu.unique {dn : M →ₗ[ℂ] N} {V0 : Submodule ℂ M} {Bt : Mu → V0 → ℂ} {B B' : Mu → N → ℂ}
    (h : IsBu dn V0 Bt B) (h' : IsBu dn V0 Bt B') (φ : Mu) {y : N}
    (hy : y ∈ LinearMap.range (iota dn V0)) : B φ y = B' φ y := by sorry
