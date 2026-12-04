-- Prove2me | Theorems.hex_24.hex_15.Thm_GlobalTheory_mem_unitaryGroup_of_norm_mulVec
-- name    : GlobalTheory.mem_unitaryGroup_of_norm_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:57:29.302831+00:00
-- url     : https://prove2.me/theorems/24157791-ad15-51fa-856b-8a0948751891
-- title:
--   Global Theory: mem unitary Group of norm mul Vec
-- statement:
--   The Global Theory construction uses the mem unitary Group of norm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryOfFrameNormConj.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryOfFrameNormConj.lean#L39-L47

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ComplexConjugate
open GlobalTheory

theorem GlobalTheory.mem_unitaryGroup_of_norm_mulVec {α : Type*} [Fintype α] [DecidableEq α] {V : Matrix α α ℂ}
    (h : ∀ w : α → ℂ, √(∑ i, ‖V.mulVec w i‖ ^ 2) = √(∑ i, ‖w i‖ ^ 2)) : V ∈ Matrix.unitaryGroup α ℂ := by sorry
