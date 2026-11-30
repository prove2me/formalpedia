-- Prove2me | Theorems.hex_11.hex_62.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_unit_prod
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.unit_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:26.371498+00:00
-- url     : https://prove2.me/theorems/11623244-472f-56e8-a7a6-29a3408df233
-- title:
--   XDivisibility Of Actions: unit prod
-- statement:
--   The XDivisibility Of Actions construction uses the unit prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L175-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L175-L185

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.unit_prod (hU : S.UnitsAt) {s : ℕ} (hs : s < ell) (g : ℕ) (T : Finset ℕ)
    (hT : ∀ s' ∈ T, s' < ell ∧ s' ≠ s) {e : S.Lv}
    (he : (∏ s' ∈ T, B.p s' ^ g) • e ∈ S.Nl s) : e ∈ S.Nl s := by sorry
