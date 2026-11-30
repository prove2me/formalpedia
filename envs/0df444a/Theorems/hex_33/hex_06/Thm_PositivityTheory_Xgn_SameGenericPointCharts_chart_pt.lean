-- Prove2me | Theorems.hex_33.hex_06.Thm_PositivityTheory_Xgn_SameGenericPointCharts_chart_pt
-- name    : PositivityTheory.Xgn.SameGenericPointCharts.chart_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:57:37.473159+00:00
-- url     : https://prove2.me/theorems/33061dd4-1f12-5843-882c-57ffcec752cd
-- title:
--   Same Generic Point Charts: chart pt
-- statement:
--   The Same Generic Point Charts construction uses the chart pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SameGenericPointCharts.lean#L60-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SameGenericPointCharts.lean#L60-L94

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_47.hex_fe.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SameGenericPointCharts
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SameGenericPointCharts

theorem PositivityTheory.Xgn.SameGenericPointCharts.chart_pt {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    {κ : Type} (x : κ → Ω) (T : CoordTie ℤ ξ x) (c : κ) (hc : x c ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] (i : B →+* Ω) (hi : Function.Injective i)
    (hx : ∀ c', x c' / x c ∈ i.range) (z : Spec (CommRingCat.of B) ⟶ X)
    (hz : Spec.map (CommRingCat.ofHom i) ≫ z = ξ) (P : Spec (CommRingCat.of B)) :
    ∃ h : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ z P, InChart ξ x c ⟨_, h⟩ := by sorry
