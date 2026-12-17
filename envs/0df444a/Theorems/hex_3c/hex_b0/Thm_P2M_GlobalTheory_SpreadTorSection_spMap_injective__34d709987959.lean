-- Prove2me | Theorems.hex_3c.hex_b0.Thm_P2M_GlobalTheory_SpreadTorSection_spMap_injective__34d709987959
-- name    : P2M_GlobalTheory_SpreadTorSection_spMap_injective__34d709987959
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:47:44.302648+00:00
-- url     : https://prove2.me/theorems/3cb0a945-db56-5286-83cc-b306bb98cac8
-- title:
--   P2 M Global Theory Spread Tor Section sp Map injective  34d709987959: P2 M Global Theory Spread Tor Section sp Map injective  34d709987959
-- statement:
--   The P2 M Global Theory Spread Tor Section sp Map injective  34d709987959 construction uses the P2 M Global Theory Spread Tor Section sp Map injective  34d709987959 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusPointSectionAlongSpreadingTrait.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusPointSectionAlongSpreadingTrait.lean#L25-L28

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_69.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionSectionEqPulledTraitPointField
import Definitions.hex_f5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointSectionAlongSpreadingTrait
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical
noncomputable section
open GlobalTheory GlobalTheory.SpreadTorSection

theorem P2M_GlobalTheory_SpreadTorSection_spMap_injective__34d709987959 {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spMap f = spMap g) :
    f = g := by sorry

alias «GlobalTheory».«SpreadTorSection».«spMap_injective'» := P2M_GlobalTheory_SpreadTorSection_spMap_injective__34d709987959
