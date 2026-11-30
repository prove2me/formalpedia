-- Prove2me | Theorems.hex_24.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_subst_one__c71dd5efa22d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_subst_one__c71dd5efa22d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:36:23.033075+00:00
-- url     : https://prove2.me/theorems/2434cf6f-43fb-5dc1-bad5-e2f216323cc5
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Fr Gauge Bil Q subst one  c71dd5efa22d: P2 M Global Theory Companion Theory Ar Flat Fr Gauge Bil Q subst one  c71dd5efa22d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Fr Gauge Bil Q subst one  c71dd5efa22d construction uses the P2 M Global Theory Companion Theory Ar Flat Fr Gauge Bil Q subst one  c71dd5efa22d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubstitutionBilinearFormTransform.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubstitutionBilinearFormTransform.lean#L134-L136

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_28.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubstitutionBilinearFormTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {d d' : ℕ}
local notation "eX" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eXv
local notation "eZ'" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eZ

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_subst_one__c71dd5efa22d {σ τ : Type} {a : σ → MvPowerSeries τ R} (ha : MvPowerSeries.HasSubst a) :
    MvPowerSeries.subst a (1 : MvPowerSeries σ R) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«FrGauge».«BilQ».«subst_one'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_subst_one__c71dd5efa22d
