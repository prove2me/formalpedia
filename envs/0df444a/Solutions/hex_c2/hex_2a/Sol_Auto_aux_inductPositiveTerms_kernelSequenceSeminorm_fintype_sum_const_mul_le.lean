-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.kernelSequenceSeminorm_fintype_sum_const_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:23.079427+00:00
-- url     : https://prove2.me/submissions/0adfe51f-0ae2-4b83-8150-0a3215b3f3a1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_1f.hex_16.Thm_Auto_aux_inductPositiveTerms_memKernelSequence_const_mul_nonneg
public import Theorems.hex_e3.hex_e2.Thm_Auto_aux_kernelSequenceSeminorm_const_mul
public import Theorems.hex_df.hex_13.Thm_Auto_aux_kernelSequenceSeminorm_finset_sum_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution
    {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {β : Type*} [Fintype β] (S : β → KernelSequence r)
    (hS : ∀ b, MemKernelSequence r (S b)) (c : ℝ) (hc : 0 ≤ c) :
    kernelSequenceSeminorm n r hr hrn (fun j y => ∑ b, c * S b j y) ≤
      ∑ b, ENNReal.ofReal c * kernelSequenceSeminorm n r hr hrn (S b) := by
  classical
  have hSc (b : β) : MemKernelSequence r (fun j y => c * S b j y) :=
    memKernelSequence_const_mul_nonneg (S b) (hS b) c hc
  calc
    _ ≤ ∑ b, kernelSequenceSeminorm n r hr hrn (fun j y => c * S b j y) := by
      simpa using
        (aux_kernelSequenceSeminorm_finset_sum_le hr hrn
          (Finset.univ : Finset β) (fun b => fun j y => c * S b j y)
          (fun b _ => hSc b))
    _ = ∑ b, ENNReal.ofReal c * kernelSequenceSeminorm n r hr hrn (S b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [aux_kernelSequenceSeminorm_const_mul hr hrn c hc]
end Auto.aux_inductPositiveTerms
