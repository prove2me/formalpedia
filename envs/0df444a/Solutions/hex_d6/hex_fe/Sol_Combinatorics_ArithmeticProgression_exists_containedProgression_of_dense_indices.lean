-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.exists_containedProgression_of_dense_indices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:55.272176+00:00
-- url     : https://prove2.me/submissions/a5978623-583e-4531-92ba-d57c2438f0b3

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
public import Theorems.hex_31.hex_36.Thm_Combinatorics_ArithmeticProgression_exists_of_density_nat
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber
attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k)
    (δ : ℝ) (hδ : 0 < δ) (m n : ℕ) (hm : densityTheoremBound k δ ≤ m)
    (A : Finset ℕ) (hAn : A ⊆ range n) (p : ℕ × ℕ) (hp : p.2 ≠ 0)
    (hdense : δ * m ≤ #(indicesIn m A p)) :
    ∃ q ∈ containedProgressions k n A,
      ∃ P : ArithmeticProgression ℕ k,
        P.start < m ∧ P.diff < m ∧
        q = (p.1 + P.start * p.2, P.diff * p.2) := by
  obtain ⟨P, hP⟩ := exists_of_density_nat k hk δ hδ m hm (indicesIn m A p)
    (by simp [indicesIn]) hdense
  have hPzero := hP ⟨0, by omega⟩
  have hPone := hP ⟨1, by omega⟩
  change P.term ⟨0, by omega⟩ ∈ indicesIn m A p at hPzero
  change P.term ⟨1, by omega⟩ ∈ indicesIn m A p at hPone
  rw [indicesIn, Finset.mem_filter] at hPzero hPone
  refine ⟨(p.1 + P.start * p.2, P.diff * p.2), ?_, P, ?_, ?_, rfl⟩
  · rw [containedProgressions, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, ?_, ?_⟩
    · unfold ArithmeticProgression.term at hPzero
      simpa only [Nat.zero_eq, zero_nsmul, Nat.add_zero] using
        Finset.mem_range.mp (hAn hPzero.2)
    · unfold ArithmeticProgression.term at hPone
      rw [one_nsmul] at hPone
      have := Finset.mem_range.mp (hAn hPone.2)
      exact lt_of_le_of_lt
        (Nat.mul_le_mul_right p.2 (Nat.le_add_left P.diff P.start))
        ((Nat.le_add_left _ p.1).trans_lt this)
    · exact mul_ne_zero P.diff_ne_zero hp
    · intro i
      have hi := hP i
      change P.term i ∈ indicesIn m A p at hi
      rw [indicesIn, Finset.mem_filter] at hi
      unfold ArithmeticProgression.term at hi
      rw [nsmul_eq_mul] at hi
      change P.start + i.val * P.diff ∈ range m ∧
        p.1 + (P.start + i.val * P.diff) * p.2 ∈ A at hi
      change p.1 + P.start * p.2 + i.val * (P.diff * p.2) ∈ A
      ring_nf at hi ⊢
      exact hi.2
  · unfold ArithmeticProgression.term at hPzero
    simpa only [Nat.zero_eq, zero_nsmul, Nat.add_zero] using
      Finset.mem_range.mp hPzero.1
  · unfold ArithmeticProgression.term at hPone
    rw [one_nsmul] at hPone
    have := Finset.mem_range.mp hPone.1
    omega
end Combinatorics.ArithmeticProgression
