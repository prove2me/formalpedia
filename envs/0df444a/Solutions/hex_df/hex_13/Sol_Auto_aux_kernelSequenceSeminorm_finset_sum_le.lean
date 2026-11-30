-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_finset_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:53.927406+00:00
-- url     : https://prove2.me/submissions/9570e894-5462-4c41-abd3-fd77e995e0f0

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f4.hex_f5.Thm_Auto_kernelSequenceSeminorm_add_le
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α : Type*} (s : Finset α) (M : α → KernelSequence k)
    (hM : ∀ a ∈ s, MemKernelSequence k (M a)) :
    kernelSequenceSeminorm n k hk hkn (fun j y => ∑ a ∈ s, M a j y) ≤
      ∑ a ∈ s, kernelSequenceSeminorm n k hk hkn (M a) := by
  classical
  revert hM
  induction s using Finset.induction_on with
  | empty =>
      intro hM
      simp [kernelSequenceSeminorm, prismForm, mToK, prismBrascampLiebForm]
  | insert a s ha ih =>
      intro hM
      have hMa : MemKernelSequence k (M a) := hM a (Finset.mem_insert_self _ _)
      have hMs : ∀ b ∈ s, MemKernelSequence k (M b) := by
        intro b hb
        exact hM b (Finset.mem_insert_of_mem hb)
      have hsum : MemKernelSequence k (fun j y => ∑ b ∈ s, M b j y) := by
        intro j
        apply aux_memW0_finset_sum
        intro b hb
        exact hMs b hb j
      calc
        kernelSequenceSeminorm n k hk hkn (fun j y => ∑ b ∈ insert a s, M b j y) =
            kernelSequenceSeminorm n k hk hkn
              (fun j y => M a j y + ∑ b ∈ s, M b j y) := by
              congr 4
              funext j y
              simp [Finset.sum_insert, ha]
        _ ≤ kernelSequenceSeminorm n k hk hkn (M a) +
            kernelSequenceSeminorm n k hk hkn (fun j y => ∑ b ∈ s, M b j y) :=
          kernelSequenceSeminorm_add_le hk hkn _ _ hMa hsum
        _ ≤ kernelSequenceSeminorm n k hk hkn (M a) +
            ∑ b ∈ s, kernelSequenceSeminorm n k hk hkn (M b) := by
          gcongr
          exact ih hMs
        _ = ∑ b ∈ insert a s, kernelSequenceSeminorm n k hk hkn (M b) := by
          simp [Finset.sum_insert, ha]
end Auto
