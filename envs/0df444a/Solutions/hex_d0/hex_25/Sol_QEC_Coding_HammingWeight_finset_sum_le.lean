-- Prove2me | solution 1 for QEC.Coding.HammingWeight_finset_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:56:45.634381+00:00
-- url     : https://prove2.me/submissions/c690924a-1ee7-4fad-aefc-35e8b7fce8a7

import Definitions.hex_8b.hex_09.Def_QEC_Coding_CodeReduction_Classical_Collapse
import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_b8.hex_6c.Thm_QEC_Coding_ClassicalWeightReduction_boundary_single
import Theorems.hex_17.hex_8d.Thm_QEC_Coding_ClassicalWeightReduction_linearMapOfBasisImages_single
import Theorems.hex_19.hex_ca.Thm_QEC_Coding_ClassicalWeightReduction_originalBoundary_single
import Theorems.hex_b8.hex_d8.Thm_QEC_Coding_HammingWeight_add_le
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.ClassicalWeightReduction.boundary_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.linearMapOfBasisImages_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.originalBoundary_single
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
open QEC QEC.Coding
open scoped BigOperators
universe u v w
namespace QEC.Coding
theorem _root_.solution
    {F : Type u} [AddCommGroup F] [DecidableEq F]
    {ι : Type v} [Fintype ι]
    {κ : Type w} (s : Finset κ) (x : κ → Word F ι) :
    HammingWeight (∑ k ∈ s, x k) ≤ ∑ k ∈ s, HammingWeight (x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (HammingWeight_add_le (x k) (∑ j ∈ s, x j)).trans
        (Nat.add_le_add_left ih _)
end QEC.Coding
