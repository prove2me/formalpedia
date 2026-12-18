-- Prove2me | Theorems.hex_2b.hex_ba.Thm_GlobalTheory_PD_PullMap_pullC_delta
-- name    : GlobalTheory.PD.PullMap.pullC_delta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:48:04.8953+00:00
-- url     : https://prove2.me/theorems/2bba623b-5952-5a95-a23a-0005db995719
-- title:
--   Pull Map: pull C delta
-- statement:
--   The Pull Map construction uses the pull C delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FlatHermRootLineDegree.lean#L133-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FlatHermRootLineDegree.lean#L133-L161

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.PullMap
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
variable {k : Type} [Field k] {E E' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']

theorem GlobalTheory.PD.PullMap.pullC_delta (τ : κ → ι) (φ : E →ₗ[k] E') (c : Finset ι → E) :
    pullC τ φ (GlobalTheory.DI.delta c) = GlobalTheory.DI.delta (pullC τ φ c) := by sorry
