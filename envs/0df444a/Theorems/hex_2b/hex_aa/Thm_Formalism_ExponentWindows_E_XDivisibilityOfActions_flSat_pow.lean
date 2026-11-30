-- Prove2me | Theorems.hex_2b.hex_aa.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_flSat_pow
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.flSat_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:24.099155+00:00
-- url     : https://prove2.me/theorems/2baaff19-cd78-5e47-96f4-5a45e247a517
-- title:
--   XDivisibility Of Actions: fl Sat pow
-- statement:
--   The XDivisibility Of Actions construction uses the fl Sat pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L442-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L442-L449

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
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.flSat_pow (h : S.FlSat) {s : ℕ} (hs : s < ell) (K : ℕ) {x : S.Lv}
    (hx : B.lc ^ K • x ∈ S.Fl s) : x ∈ S.Fl s := by sorry
