-- Prove2me | solution 1 for Auto.exists_perm_dot_le_of_upper_subset_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:03:56.507973+00:00
-- url     : https://prove2.me/submissions/a87dd5c8-efbd-4f8e-9216-36d0ad41d806

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_d3.hex_6d.Thm_Auto_dot_le_of_prefix_sums
public import Theorems.hex_c1.hex_c5.Thm_Auto_prefixSum_congr
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (b x : Fin n → ℝ)
    (hsum : ∑ i, x i = ∑ i, b i)
    (hupper : ∀ I : Finset (Fin n),
      ∑ i ∈ I, x i ≤ prefixSum b I.card (by simpa using Finset.card_le_univ I)) :
    ∀ c : Fin n → ℝ, ∃ σ : Equiv.Perm (Fin n),
      ∑ i, c i * x i ≤ ∑ i, c i * b (σ i) := by
  classical
  intro c
  let τ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ -c i)
  let c' : ℕ → ℝ := fun i ↦ if hi : i < n then c (τ ⟨i, hi⟩) else 0
  let x' : ℕ → ℝ := fun i ↦ if hi : i < n then x (τ ⟨i, hi⟩) else 0
  let b' : ℕ → ℝ := fun i ↦ if hi : i < n then b ⟨i, hi⟩ else 0
  have hc' : ∀ i, i < n - 1 → c' (i + 1) ≤ c' i := by
    intro i hi
    have hi0 : i < n := lt_of_lt_of_le hi (Nat.sub_le n 1)
    have hi1 : i + 1 < n := by omega
    have hsorted := Tuple.monotone_sort (fun j ↦ -c j)
    have hle : (-c) (τ ⟨i, hi0⟩) ≤ (-c) (τ ⟨i + 1, hi1⟩) := by
      simpa [τ, Function.comp_apply] using
        hsorted (Fin.mk_le_mk.mpr (Nat.le_succ i))
    dsimp [c']
    simp only [dif_pos hi0, dif_pos hi1]
    simpa only [Pi.neg_apply] using (neg_le_neg_iff.mp hle)
  have hsum' : ∑ i ∈ Finset.range n, x' i = ∑ i ∈ Finset.range n, b' i := by
    have hxsum : (∑ i ∈ Finset.range n, x' i) = ∑ i : Fin n, x (τ i) := by
      rw [← Fin.sum_univ_eq_sum_range x' n]
      apply Finset.sum_congr rfl
      intro i _
      simp [x', i.isLt]
    have hbsum : (∑ i ∈ Finset.range n, b' i) = ∑ i : Fin n, b i := by
      rw [← Fin.sum_univ_eq_sum_range b' n]
      apply Finset.sum_congr rfl
      intro i _
      simp [b', i.isLt]
    rw [hxsum, hbsum, Equiv.sum_comp τ]
    exact hsum
  have hpref' : ∀ k, k ≤ n →
      ∑ i ∈ Finset.range k, x' i ≤ ∑ i ∈ Finset.range k, b' i := by
    intro k hk
    let I : Finset (Fin n) :=
      (Finset.univ : Finset (Fin k)).map ((Fin.castLEEmb hk).trans τ.toEmbedding)
    have hI := hupper I
    have hcard : I.card = k := by
      simp [I]
    have hxI : (∑ i ∈ I, x i) = ∑ i ∈ Finset.range k, x' i := by
      calc
        (∑ i ∈ I, x i) = ∑ i : Fin k, x (τ (Fin.castLE hk i)) := by simp [I]
        _ = ∑ i : Fin k, x' i := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [x', dif_pos (i.isLt.trans_le hk)]
          congr 2
        _ = ∑ i ∈ Finset.range k, x' i := Fin.sum_univ_eq_sum_range x' k
    have hbI : (∑ i ∈ Finset.range k, b' i) = prefixSum b k hk := by
      calc
        (∑ i ∈ Finset.range k, b' i) = ∑ i : Fin k, b' i :=
          (Fin.sum_univ_eq_sum_range b' k).symm
        _ = ∑ i : Fin k, b (Fin.castLE hk i) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [b', dif_pos (i.isLt.trans_le hk)]
          congr 1
        _ = prefixSum b k hk := rfl
    calc
      ∑ i ∈ Finset.range k, x' i = ∑ i ∈ I, x i := hxI.symm
      _ ≤ prefixSum b I.card _ := hI
      _ = prefixSum b k hk := prefixSum_congr b hcard _ _
      _ = ∑ i ∈ Finset.range k, b' i := hbI.symm
  have hdot := dot_le_of_prefix_sums n c' x' b' hc' hsum' hpref'
  have hleft : (∑ i ∈ Finset.range n, c' i * x' i) = ∑ i, c i * x i := by
    rw [show (∑ i ∈ Finset.range n, c' i * x' i) =
        ∑ i : Fin n, c (τ i) * x (τ i) by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ c' i * x' i) n]
      apply Finset.sum_congr rfl
      intro i _
      simp [c', x', i.isLt]]
    exact Equiv.sum_comp τ (fun i ↦ c i * x i)
  have hright : (∑ i ∈ Finset.range n, c' i * b' i) =
      ∑ i, c i * b (τ.symm i) := by
    rw [show (∑ i ∈ Finset.range n, c' i * b' i) =
        ∑ i : Fin n, c (τ i) * b i by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ c' i * b' i) n]
      apply Finset.sum_congr rfl
      intro i _
      simp [c', b', i.isLt]]
    simpa using Equiv.sum_comp τ (fun i ↦ c i * b (τ.symm i))
  refine ⟨τ.symm, ?_⟩
  rwa [hleft, hright] at hdot
end Auto
