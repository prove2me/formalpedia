-- Prove2me | Theorems.hex_13.hex_a4.Thm_GlobalTheory_Pass_LocDual_lenMod_eq_height_map
-- name    : GlobalTheory.Pass.LocDual.lenMod_eq_height_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:53.177989+00:00
-- url     : https://prove2.me/theorems/13a4002a-610a-5dcd-9fee-0ac7b3604fa0
-- title:
--   Loc Dual: len Mod eq height map
-- statement:
--   The Loc Dual construction uses the len Mod eq height map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthModuloSpanLeOfForallFinset.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthModuloSpanLeOfForallFinset.lean#L8-L18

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

theorem GlobalTheory.Pass.LocDual.lenMod_eq_height_map {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (S H : Submodule O M) : BlochKatoDuality.lenMod S H = Order.height (S.map H.mkQ) := by sorry
