-- Prove2me | Theorems.hex_27.hex_60.Thm_GroundTheory_Automorphic_GJMatrix_prod_cosetInd
-- name    : GroundTheory.Automorphic.GJMatrix.prod_cosetInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:43:42.580748+00:00
-- url     : https://prove2.me/theorems/2760da09-b3b0-5787-aa7b-8d7ba398fcea
-- title:
--   GJMatrix: prod coset Ind
-- statement:
--   The GJMatrix construction uses the prod coset Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L110-L114

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable {X : Type*} [AddCommGroup X]
variable [TopologicalSpace X] [IsTopologicalAddGroup X] {𝓗 : Set (AddSubgroup X)}
omit [TopologicalSpace X] [IsTopologicalAddGroup X]

theorem GroundTheory.Automorphic.GJMatrix.prod_cosetInd {ι : Type*} [Fintype ι] (H : AddSubgroup X) (a x : ι → X) :
    ∏ i, cosetInd H (a i) (x i) = cosetInd (AddSubgroup.pi Set.univ fun _ : ι ↦ H) a x := by sorry
