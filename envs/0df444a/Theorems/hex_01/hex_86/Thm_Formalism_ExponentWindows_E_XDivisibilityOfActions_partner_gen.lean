-- Prove2me | Theorems.hex_01.hex_86.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_partner_gen
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.partner_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:22.665055+00:00
-- url     : https://prove2.me/theorems/01866332-5beb-5c88-b14e-af5ffa6b55ab
-- title:
--   XDivisibility Of Actions: partner gen
-- statement:
--   The XDivisibility Of Actions construction uses the partner gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L485-L588
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L485-L588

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
open XDivisibilityOfActions

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.partner_gen {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type}
    [AddCommGroup V] [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ}
    {Λ : PowerSeries O} {r : ℕ} (S : LevelData L c ell Λ r) {j M g sig : ℕ} {e : Fin r → V}
    (hj : j ≤ ell) (hG : B.Good j M g) (hT : B.Trunc j M g sig)
    (he : Submodule.span (PowerSeries O) (Set.range e) = L.N (c - (ell : ZMod n)))
    (h9 : L.GamN (c - (ell : ZMod n))) (hH : L.H (c - (ell : ZMod n)) M)
    (hI : L.Hinv (c - (ell : ZMod n)) M e) (hP : Function.Bijective fun v : V => Λ • v)
    (hA : S.LocalizesConst M e) (hF : S.FlP (B.ff' ell j M g)) (hS : S.FlSat) : S.Partner sig := by sorry
