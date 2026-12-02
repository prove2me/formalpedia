-- Prove2me | Theorems.hex_30.hex_c5.Thm_GlobalTheory_Pass_LocDual_lenMod_span_le_of_finset
-- name    : GlobalTheory.Pass.LocDual.lenMod_span_le_of_finset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:52:22.72216+00:00
-- url     : https://prove2.me/theorems/30c5d386-0eb0-5885-90d3-3c8562da1930
-- title:
--   Loc Dual: len Mod span le of finset
-- statement:
--   The Loc Dual construction uses the len Mod span le of finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthModuloSpanLeOfForallFinset.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthModuloSpanLeOfForallFinset.lean#L64-L73

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthModuloSpanLeOfForallFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual

theorem GlobalTheory.Pass.LocDual.lenMod_span_le_of_finset : ∀ {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (S : Set M) (H : Submodule O M) (b : ℕ∞),
    (∀ F : Finset M, (↑F : Set M) ⊆ S → BlochKatoDuality.lenMod (Submodule.span O (↑F : Set M)) H ≤ b) →
    BlochKatoDuality.lenMod (Submodule.span O S) H ≤ b := by sorry
