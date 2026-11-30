-- Prove2me | Theorems.hex_01.hex_dd.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_nd_smul
-- name    : PositivityTheory.Xgp.c_bm_exists_boundary.nd_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:17:36.330286+00:00
-- url     : https://prove2.me/theorems/01ddbc82-e6dc-54cd-9aad-b439a5acfbd7
-- title:
--   c bm exists boundary: nd smul
-- statement:
--   The c bm exists boundary construction uses the nd smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMapConj.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMapConj.lean#L101-L108

import Mathlib
import Definitions.hex_76.hex_d6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsFrames
import Definitions.hex_55.hex_5c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Filter Topology
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem PositivityTheory.Xgp.c_bm_exists_boundary.nd_smul (a : K → ℕ) (c : K → ℂ) (z : (Σ k, J k) → ℂ) :
    nd a (fun p => c p.1 * z p) = (∏ k, ‖c k‖ ^ (2 * a k)) * nd a z := by sorry
