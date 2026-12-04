-- Prove2me | Theorems.hex_43.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_sum_sum_mul_f5ca09c48aef
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_sum_sum_mul_f5ca09c48aef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:23:59.651151+00:00
-- url     : https://prove2.me/theorems/43fd4542-2689-4e75-8f11-4368392999cc
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection sum sum mul f5ca09c48aef: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection sum sum mul f5ca09c48aef
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection sum sum mul f5ca09c48aef construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection sum sum mul f5ca09c48aef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L29-L37

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_sum_sum_mul_f5ca09c48aef {M : Matrix X Y ℤ} {N : Matrix Y X ℤ} (h : M * N = 1) (v : X → ℂ) (x : X) :
    ∑ y, (∑ x', v x' * (M x' y : ℂ)) * (N y x : ℂ) = v x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«sum_sum_mul» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_sum_sum_mul_f5ca09c48aef
