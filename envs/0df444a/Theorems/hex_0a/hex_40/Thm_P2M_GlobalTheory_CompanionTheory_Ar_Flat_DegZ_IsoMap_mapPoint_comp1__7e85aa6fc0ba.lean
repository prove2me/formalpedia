-- Prove2me | Theorems.hex_0a.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_mapPoint_comp1__7e85aa6fc0ba
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_mapPoint_comp1__7e85aa6fc0ba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:44.825683+00:00
-- url     : https://prove2.me/theorems/0a409595-5bd9-56ab-bc89-c59ff1b6cfe6
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Deg Z Iso Map map Point comp1  7e85aa6fc0ba: P2 M Global Theory Companion Theory Ar Flat Deg Z Iso Map map Point comp1  7e85aa6fc0ba
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Deg Z Iso Map map Point comp1  7e85aa6fc0ba construction uses the P2 M Global Theory Companion Theory Ar Flat Deg Z Iso Map map Point comp1  7e85aa6fc0ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionHiddenFirst.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionHiddenFirst.lean#L46-L49

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_f8.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextChangeSecondFactor
import Definitions.hex_09.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_mapPoint_comp1__7e85aa6fc0ba {n : ℕ} (φ : Pt R 1 d) {a : Pt R n d} (ha : Zp a) :
    mP f (comp1 φ a) = comp1 (mP f φ) (mP f a) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«DegZ».«IsoMap».«mapPoint_comp1'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_mapPoint_comp1__7e85aa6fc0ba
