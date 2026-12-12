-- Prove2me | Theorems.hex_29.hex_d7.Thm_GlobalTheory_PolFan_not_isPrim_zero
-- name    : GlobalTheory.PolFan.not_isPrim_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:08:01.085274+00:00
-- url     : https://prove2.me/theorems/29d7dbfc-6e57-56e8-a5be-cafdcb8b5435
-- title:
--   Pol Fan: not is Prim zero
-- statement:
--   The Pol Fan construction uses the not is Prim zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotIsPrimZero.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotIsPrimZero.lean#L28-L30

import Mathlib
import Definitions.hex_36.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SimpLabMinValOne
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] (bar : O → O) {X : Type} [AddCommGroup X] [Module O X]
variable {bar}

theorem GlobalTheory.PolFan.not_isPrim_zero : ¬ IsPrim bar (0 : balForms bar X) := by sorry
