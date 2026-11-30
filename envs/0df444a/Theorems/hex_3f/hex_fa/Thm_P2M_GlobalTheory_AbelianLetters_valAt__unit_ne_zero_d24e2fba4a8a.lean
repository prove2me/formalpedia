-- Prove2me | Theorems.hex_3f.hex_fa.Thm_P2M_GlobalTheory_AbelianLetters_valAt__unit_ne_zero_d24e2fba4a8a
-- name    : P2M_GlobalTheory_AbelianLetters_valAt__unit_ne_zero_d24e2fba4a8a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:14.902126+00:00
-- url     : https://prove2.me/theorems/3ffa0626-3014-5c8f-8203-dc643a4a8e5a
-- title:
--   P2 M Global Theory Abelian Letters val At  unit ne zero d24e2fba4a8a: P2 M Global Theory Abelian Letters val At  unit ne zero d24e2fba4a8a
-- statement:
--   The P2 M Global Theory Abelian Letters val At  unit ne zero d24e2fba4a8a construction uses the P2 M Global Theory Abelian Letters val At  unit ne zero d24e2fba4a8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusCoordinateRatioDifferentiableAtOrigin.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusCoordinateRatioDifferentiableAtOrigin.lean#L20-L23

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

theorem P2M_GlobalTheory_AbelianLetters_valAt__unit_ne_zero_d24e2fba4a8a {X : Scheme.{0}} (x : Sp ℂ ⟶ X) {U : X.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (f : Γ(X, U)ˣ) :
    valAt' x U f.val ≠ 0 := by sorry

alias «GlobalTheory».«AbelianLetters».«valAt'_unit_ne_zero» := P2M_GlobalTheory_AbelianLetters_valAt__unit_ne_zero_d24e2fba4a8a
