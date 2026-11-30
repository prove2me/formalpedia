-- Prove2me | Theorems.hex_3e.hex_14.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_bij_Lam
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.bij_Lam
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:42.486416+00:00
-- url     : https://prove2.me/theorems/3e14c23f-cb9a-58fd-acb7-64455f98302f
-- title:
--   XDivisibility Of Actions: bij Lam
-- statement:
--   The XDivisibility Of Actions construction uses the bij Lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L314-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L314-L321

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
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.bij_Lam (H : ℕ → ℕ) (ell : ℕ) (h : ∀ s < ell, L.Inv (B.p s)) :
    Function.Bijective fun v : V => Formalism.ExponentWindows.abelian₂ B.p H ell • v := by sorry
