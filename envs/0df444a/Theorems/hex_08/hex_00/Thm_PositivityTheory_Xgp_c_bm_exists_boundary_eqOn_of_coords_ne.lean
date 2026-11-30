-- Prove2me | Theorems.hex_08.hex_00.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_eqOn_of_coords_ne
-- name    : PositivityTheory.Xgp.c_bm_exists_boundary.eqOn_of_coords_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:17:35.791035+00:00
-- url     : https://prove2.me/theorems/08008424-ddd8-57eb-b38a-e527ccae02d2
-- title:
--   c bm exists boundary: eq On of coords ne
-- statement:
--   The c bm exists boundary construction uses the eq On of coords ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMapConj.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMapConj.lean#L57-L65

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
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)

theorem PositivityTheory.Xgp.c_bm_exists_boundary.eqOn_of_coords_ne {β : Type} [NormedAddCommGroup β] (ψ : OpenPartialHomeomorph X (Fin e → ℂ))
    {O : Set X} (hO : IsOpen O) (hOψ : O ⊆ ψ.source) {f g : X → β} (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (h : ∀ y ∈ O, (∀ i, ψ y i ≠ 0) → f y = g y) : ∀ y ∈ O, f y = g y := by sorry
