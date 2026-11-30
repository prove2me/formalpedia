-- Prove2me | Theorems.hex_08.hex_c9.Thm_GlobalTheory_ZH_mem_span_rows_iff_vecMul_inv
-- name    : GlobalTheory.ZH.mem_span_rows_iff_vecMul_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:30:33.619159+00:00
-- url     : https://prove2.me/theorems/08c95c77-9b14-5193-a1dd-ce44a3a39dbc
-- title:
--   ZH: mem span rows iff vec Mul inv
-- statement:
--   The ZH construction uses the mem span rows iff vec Mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/MemSpanRowsOfForallValuationRing.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/MemSpanRowsOfForallValuationRing.lean#L12-L28

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsOfForallValuationRing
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH

theorem GlobalTheory.ZH.mem_span_rows_iff_vecMul_inv {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω)
    {J : Type} [Fintype J] [DecidableEq J] {c : Matrix J J Ω} (hc : c.det ≠ 0) (v : J → Ω) :
    v ∈ Submodule.span S (Set.range c) ↔ ∀ j, Matrix.vecMul v c⁻¹ j ∈ S := by sorry
