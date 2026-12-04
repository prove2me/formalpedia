-- Prove2me | Theorems.hex_35.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp__5975579433e5
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp__5975579433e5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:59:13.350153+00:00
-- url     : https://prove2.me/theorems/35e0aa88-b688-58e1-b0b9-86f769733d90
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection is Good Proj comp  5975579433e5: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection is Good Proj comp  59755794
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection is Good Proj comp  5975579433e5 construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection is Good Proj comp  5975579433e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L104-L109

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
variable {A : Matrix X Y ℤ} {B : Matrix Y X ℤ}

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp__5975579433e5 (hAB : A * B = 1) (hBA : B * A = 1) {Q : Ideal (MRing (dualBlocks X))}
    {Ψ : (((k : Unit) → dualBlocks X k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    (h : IsGoodProj Q Ψ) : IsGoodProj (Q.comap (intCoordSubst A)) (Ψ ∘ₗ segreMap B) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«isGoodProj_comp'» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp__5975579433e5
