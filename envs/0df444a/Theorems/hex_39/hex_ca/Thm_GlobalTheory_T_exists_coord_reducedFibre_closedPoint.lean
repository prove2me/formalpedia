-- Prove2me | Theorems.hex_39.hex_ca.Thm_GlobalTheory_T_exists_coord_reducedFibre_closedPoint
-- name    : GlobalTheory.T.exists_coord_reducedFibre_closedPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:28:22.86819+00:00
-- url     : https://prove2.me/theorems/39cae9b3-beb9-5539-8368-133789721c2d
-- title:
--   T: exists coord reduced Fibre closed Point
-- statement:
--   The T construction uses the exists coord reduced Fibre closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCoordReducedFibreClosedPointStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCoordReducedFibreClosedPointStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoordReducedFibreClosedPoint
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoordReducedFibreClosedPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ

theorem GlobalTheory.T.exists_coord_reducedFibre_closedPoint : ∀ C : Core, C.HasTests → C.Fib → ∀ w : C.G.toScheme, IsClosed ({w} : Set C.G.toScheme) → ∃ (W : C.G.toScheme.Opens) (hw : w ∈ W) (u : Fin C.g → Γ(C.G.toScheme, W)), IsAffineOpen W ∧ C.Coord w W hw u := by sorry
