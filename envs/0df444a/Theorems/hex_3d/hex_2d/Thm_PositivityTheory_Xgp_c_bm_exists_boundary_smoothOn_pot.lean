-- Prove2me | Theorems.hex_3d.hex_2d.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_smoothOn_pot
-- name    : PositivityTheory.Xgp.c_bm_exists_boundary.smoothOn_pot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:26:26.388486+00:00
-- url     : https://prove2.me/theorems/3d2d7019-e51f-5ab4-8b6d-9af17f2c5888
-- title:
--   c bm exists boundary: smooth On pot
-- statement:
--   The c bm exists boundary construction uses the smooth On pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ContinuousOnPot.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ContinuousOnPot.lean#L22-L36

import Mathlib
import Definitions.hex_55.hex_5c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj
import Definitions.hex_61.hex_00.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnPot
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
open scoped ComplexOrder ContDiff
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Filter Topology
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)

theorem PositivityTheory.Xgp.c_bm_exists_boundary.smoothOn_pot {V : Set X} {ι' : Type} [Fintype ι'] (f : ι' → X → ℂ) (hf : ∀ j, A.HoloOn V (f j))
    (g : X → (Σ k, J k) → ℂ) (hg : ∀ p, A.HoloOn V (fun y => g y p)) (a : ι' → K → ℕ)
    (hnd : ∀ y ∈ V, ∀ j, 0 < nd (a j) (g y)) (hpos : ∀ y ∈ V, 0 < ∑ j, ‖f j y‖ ^ 2 / nd (a j) (g y)) (c : ℝ) :
    A.SmoothOn V (fun y => c - (1 / 2) * Real.log (∑ j, ‖f j y‖ ^ 2 / nd (a j) (g y))) := by sorry
