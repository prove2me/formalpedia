-- Prove2me | solution 1 for SumsDifferences.pushEntropy_eq_entropy_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:22.951662+00:00
-- url     : https://prove2.me/submissions/7872c1d7-e0d6-4230-8e1f-3d81fb5010f5

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {t : Finset ι} {ν : ι → ℝ}
    (hν : ∀ i ∈ t, 0 ≤ ν i) {ψ : ι → α}
    (hinj : ∀ i ∈ t, ∀ j ∈ t, ψ i = ψ j → 0 < ν i → 0 < ν j → i = j) :
    pushEntropy t ν ψ = entropy t ν := by
  classical
  have hfib : ∑ a ∈ t.image ψ, ∑ i ∈ t.filter (fun i => ψ i = a), Real.negMulLog (ν i)
      = entropy t ν :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem ψ hi) _
  rw [← hfib]
  refine Finset.sum_congr rfl fun a _ => ?_
  set F := t.filter (fun i => ψ i = a) with hF
  have hFsub : F ⊆ t := Finset.filter_subset _ _
  by_cases hpos : ∃ i ∈ F, 0 < ν i
  · obtain ⟨i0, hi0, hi0pos⟩ := hpos
    have hvanish : ∀ j ∈ F, j ≠ i0 → ν j = 0 := by
      intro j hj hne
      rcases eq_or_lt_of_le (hν j (hFsub hj)) with h | h
      · exact h.symm
      · exact absurd (hinj j (hFsub hj) i0 (hFsub hi0)
          (by rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hi0).2]) h hi0pos) hne
    have h1 : pushWeight t ν ψ a = ν i0 := by
      rw [show pushWeight t ν ψ a = ∑ j ∈ F, ν j from rfl]
      exact Finset.sum_eq_single_of_mem i0 hi0 (fun j hj hne => hvanish j hj hne)
    have h2 : ∑ j ∈ F, Real.negMulLog (ν j) = Real.negMulLog (ν i0) :=
      Finset.sum_eq_single_of_mem i0 hi0
        (fun j hj hne => by rw [hvanish j hj hne]; simp)
    rw [h1, h2]
  · push_neg at hpos
    have hzero : ∀ j ∈ F, ν j = 0 := fun j hj =>
      le_antisymm (hpos j hj) (hν j (hFsub hj))
    have h1 : pushWeight t ν ψ a = 0 := by
      rw [show pushWeight t ν ψ a = ∑ j ∈ F, ν j from rfl]
      exact Finset.sum_eq_zero hzero
    rw [h1]
    rw [Finset.sum_congr rfl (fun j hj => by rw [hzero j hj])]
    simp
end SumsDifferences
