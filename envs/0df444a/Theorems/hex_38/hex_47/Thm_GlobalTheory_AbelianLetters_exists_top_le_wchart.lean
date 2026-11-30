-- Prove2me | Theorems.hex_38.hex_47.Thm_GlobalTheory_AbelianLetters_exists_top_le_wchart
-- name    : GlobalTheory.AbelianLetters.exists_top_le_wchart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:09:30.744739+00:00
-- url     : https://prove2.me/theorems/38474e49-e502-5c2d-9f2c-943445b24c39
-- title:
--   Abelian Letters: exists top le wchart
-- statement:
--   The Abelian Letters construction uses the exists top le wchart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusCoordinateRatioDifferentiableAtOrigin.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusCoordinateRatioDifferentiableAtOrigin.lean#L13-L18

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioDifferentiableAtOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
open Filter Topology
open GlobalTheory GlobalTheory.AbelianLetters

theorem GlobalTheory.AbelianLetters.exists_top_le_wchart {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K]
    (φ : K → (Sp ℂ ⟶ X)) : ∃ j, ⊤ ≤ LB.wchart L φ j := by sorry
