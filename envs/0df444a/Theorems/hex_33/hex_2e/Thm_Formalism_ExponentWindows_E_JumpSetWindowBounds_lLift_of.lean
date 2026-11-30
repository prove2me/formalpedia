-- Prove2me | Theorems.hex_33.hex_2e.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_lLift_of
-- name    : Formalism.ExponentWindows.E.JumpSetWindowBounds.lLift_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:36:50.338886+00:00
-- url     : https://prove2.me/theorems/332e5e17-89ca-4cc8-9c76-caf375cee311
-- title:
--   Jump Set Window Bounds: l Lift of
-- statement:
--   The Jump Set Window Bounds construction uses the l Lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFinal.lean#L340-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFinal.lean#L340-L402

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V₁ V₂ : Type} [AddCommGroup V₁]
  [Module (PowerSeries O) V₁] [AddCommGroup V₂] [Module (PowerSeries O) V₂]
  {L₁ : Lat B n V₁} {L₂ : Lat B n V₂}

theorem Formalism.ExponentWindows.E.JumpSetWindowBounds.lLift_of {h : LatHom L₁ L₂} {c' : ZMod n} {r₁ r₂ : ℕ} {e₁ : Fin r₁ → V₁} {e₂ : Fin r₂ → V₂}
    {prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)} {rr : ℕ}
    (hs₁ : Submodule.span (PowerSeries O) (Set.range e₁) = L₁.N c')
    (hs₂ : Submodule.span (PowerSeries O) (Set.range e₂) = L₂.N c')
    (hi : LinearIndependent (PowerSeries O) e₂)
    (hp : ∀ k, h.f (e₁ k) - ∑ l, C (LinearMap.toMatrix' prL l k) • e₂ l ∈ sm (X : PowerSeries O) (L₂.N c'))
    (hW : h.WPrime c' rr) : LLift B.ℓ rr prL := by sorry
