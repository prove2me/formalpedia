-- Prove2me | solution 1 for Auto.aux_sandwich_prismForm_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:43.757495+00:00
-- url     : https://prove2.me/submissions/32e549f5-0857-4323-b5ef-24c7fd5fb877

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_7a.hex_62.Thm_Auto_aux_mToK_finset_sum
public import Theorems.hex_4d.hex_65.Thm_Auto_aux_prismBrascampLiebForm_finset_sum
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α : Type*} (s : Finset α) (M : α → MKernel k)
    (hM : ∀ a ∈ s, MemW0 (M a))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismForm n k hk hkn (fun y => ∑ a ∈ s, M a y) (fun i => F i) =
      ∑ a ∈ s, prismForm n k hk hkn (M a) (fun i => F i) := by
  classical
  let e : Fin (Fintype.card {a // a ∈ s}) ≃ {a // a ∈ s} :=
    (Fintype.equivFin {a // a ∈ s}).symm
  let M' : Fin (Fintype.card {a // a ∈ s}) → MKernel k := fun q => M (e q).1
  have hM' (q : Fin (Fintype.card {a // a ∈ s})) : MemW0 (M' q) :=
    hM (e q).1 (e q).2
  have hsum (f : α → ℝ) : (∑ q, f (e q).1) = ∑ a ∈ s, f a := by
    calc
      (∑ q, f (e q).1) = ∑ a : {a // a ∈ s}, f a.1 :=
        Equiv.sum_comp e (fun a => f a.1)
      _ = ∑ a ∈ s, f a := by simpa using Finset.sum_attach s f
  have hsumM (y : RealVector k × RealVector k) :
      (∑ q, M' q y) = ∑ a ∈ s, M a y := by
    simpa [M'] using hsum (fun a => M a y)
  have hsumP :
      (∑ q, prismBrascampLiebForm n k hk hkn (mToK k hk (M' q))
        (fun i x => F i x)) =
        ∑ a ∈ s, prismBrascampLiebForm n k hk hkn (mToK k hk (M a))
          (fun i x => F i x) := by
    simpa [M'] using hsum (fun a =>
      prismBrascampLiebForm n k hk hkn (mToK k hk (M a)) (fun i x => F i x))
  calc
    prismForm n k hk hkn (fun y => ∑ a ∈ s, M a y) (fun i => F i) =
        prismBrascampLiebForm n k hk hkn (mToK k hk (fun y => ∑ q, M' q y))
          (fun i x => F i x) := by
      congr 3
      funext y
      exact (hsumM y).symm
    _ = prismBrascampLiebForm n k hk hkn (fun z => ∑ q, mToK k hk (M' q) z)
          (fun i x => F i x) := by
      rw [aux_mToK_finset_sum k (Fintype.card {a // a ∈ s}) hk M' hM']
    _ = ∑ q, prismBrascampLiebForm n k hk hkn (mToK k hk (M' q))
          (fun i x => F i x) := by
      apply aux_prismBrascampLiebForm_finset_sum
      intro q
      exact mToK_memW0 n k hk hkn (M' q) (hM' q)
    _ = ∑ a ∈ s, prismBrascampLiebForm n k hk hkn (mToK k hk (M a))
          (fun i x => F i x) := hsumP
    _ = ∑ a ∈ s, prismForm n k hk hkn (M a) (fun i => F i) := by rfl
end Auto
