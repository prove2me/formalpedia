-- Prove2me | Theorems.hex_19.hex_3e.Thm_PositivityTheory_Xgn_ValuationOrder_exists_unit_val
-- name    : PositivityTheory.Xgn.ValuationOrder.exists_unit_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:52:46.938104+00:00
-- url     : https://prove2.me/theorems/193e23cc-9f89-4cc8-9974-3a9a628b5533
-- title:
--   Valuation Order: exists unit val
-- statement:
--   The Valuation Order construction uses the exists unit val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L69-L77

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ValuationOrder
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}

theorem PositivityTheory.Xgn.ValuationOrder.exists_unit_val (hξ : IsCptGen ξ) {h : genPt ξ ⤳ centre z} {b : Ω} (hb : unitAt ξ ⟨centre z, h⟩ b) :
    ∃ u : Rˣ, ValAt ξ z b u := by sorry
