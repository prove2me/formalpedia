-- Prove2me | Theorems.hex_2c.hex_c5.Thm_PositivityTheory_Xgn_ValuationOrder_valAt_comp
-- name    : PositivityTheory.Xgn.ValuationOrder.valAt_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:44:24.139659+00:00
-- url     : https://prove2.me/theorems/2cc56668-b047-4577-b4ea-9046c21a9a97
-- title:
--   Valuation Order: val At comp
-- statement:
--   The Valuation Order construction uses the val At comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L35-L42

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

theorem PositivityTheory.Xgn.ValuationOrder.valAt_comp {V C : Type} [CommRing V] [IsLocalRing V] [CommRing C] [IsLocalRing C]
    (φ : V →+* C) {z : Spec (CommRingCat.of V) ⟶ X}
    (h : genPt ξ ⤳ centre (Spec.map (CommRingCat.ofHom φ) ≫ z)) {a : Ω} {r : V} (hv : ValAt ξ z a r) :
    ValAt ξ (Spec.map (CommRingCat.ofHom φ) ≫ z) a (φ r) := by sorry
