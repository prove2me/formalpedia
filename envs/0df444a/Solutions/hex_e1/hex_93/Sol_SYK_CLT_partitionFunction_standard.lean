-- Prove2me | solution 1 for SYK.CLT.partitionFunction_standard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:43.19907+00:00
-- url     : https://prove2.me/submissions/7a180416-ff26-49a0-912f-5c6047fc8297

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
public import Definitions.hex_d7.hex_2f.Def_SYK_CLT_Normalization
public import Theorems.hex_2f.hex_2f.Thm_SYK_CLT_partitionFunction_eq_trace_div_card
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution (P : Params) (hN : Even P.N) (z : ℂ)
    (g : CouplingSpace P.N P.q) :
    partitionFunction P (standardMajoranaSystem P.N hN) z g =
      ((2 : ℂ) ^ (P.N / 2))⁻¹ *
        SYK.partitionFunction z
          (normalizedHamiltonian P (standardMajoranaSystem P.N hN) g) := by
  rw [partitionFunction_eq_trace_div_card, standardBasis_card]
  simp only [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_comm]
end SYK.CLT
