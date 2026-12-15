-- Prove2me | solution 1 for Erdos881.private_target_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:30:26.65058+00:00
-- url     : https://prove2.me/submissions/7e93add8-6c4c-4f8c-85d6-ad88e382c789

import Mathlib
import Definitions.hex_0a.hex_d2.Def_E881_Basic

section
open Filter

namespace Erdos881

lemma IsSumOf.mono {A A' : Set ℕ} {k n : ℕ} (h : A ⊆ A') (hn : IsSumOf A k n) :
    IsSumOf A' k n := by
  obtain ⟨f, hf, rfl⟩ := hn
  exact ⟨f, fun i => h (hf i), rfl⟩

/-- Adding one more summand from `A`. -/
lemma IsSumOf.add {A : Set ℕ} {k m a : ℕ} (hm : IsSumOf A k m) (ha : a ∈ A) :
    IsSumOf A (k + 1) (m + a) := by
  obtain ⟨f, hf, rfl⟩ := hm
  refine ⟨Fin.snoc f a, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hf j
  · simp [Fin.sum_univ_castSucc]

lemma isAsymptoticAddBasisOfOrder_iff {A : Set ℕ} {k : ℕ} :
    IsAsymptoticAddBasisOfOrder A k ↔ ∃ N, ∀ n, N ≤ n → IsSumOf A k n := by
  rw [IsAsymptoticAddBasisOfOrder, Nat.cofinite_eq_atTop, eventually_atTop]

/-- A basis of any order is nonempty. -/
lemma IsAsymptoticAddBasisOfOrder.nonempty {A : Set ℕ} {k : ℕ}
    (hA : IsAsymptoticAddBasisOfOrder A k) : A.Nonempty := by
  obtain ⟨N, hN⟩ := isAsymptoticAddBasisOfOrder_iff.1 hA
  obtain ⟨f, hf, hsum⟩ := hN (N + 1) (by omega)
  cases k with
  | zero => simp at hsum
  | succ k => exact ⟨f 0, hf 0⟩

/-- Padding: a basis of order `k` is a basis of order `k + 1`. -/
lemma IsAsymptoticAddBasisOfOrder.succ {A : Set ℕ} {k : ℕ}
    (hA : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A (k + 1) := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨N, hN⟩ := isAsymptoticAddBasisOfOrder_iff.1 hA
  refine isAsymptoticAddBasisOfOrder_iff.2 ⟨N + a, fun n hn => ?_⟩
  have := (hN (n - a) (by omega)).add ha
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- If `a ∈ B` and infinitely many integers are not sums of `k + 1` elements of `A \ {a}`, then
`A \ B` is not a basis of order `k + 1`. -/
theorem not_basis_of_private {A B : Set ℕ} {k a : ℕ} (ha : a ∈ B)
    (hpriv : {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  intro hB
  have hsub : A \ B ⊆ A \ {a} := Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.2 ha)
  have hfin : {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Finite :=
    eventually_cofinite.1 (Filter.Eventually.mono hB fun _ hn => IsSumOf.mono hsub hn)
  exact hpriv hfin

end Erdos881
end

open Filter
open Erdos881
theorem solution {A : Set ℕ} {k : ℕ} (hA : IsAsymptoticAddBasisOfOrder A k)
    (hpriv : ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    IsMinimalAsymptoticAddBasisOfOrder k A ∧
      ¬ ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  refine ⟨⟨hA, fun B hBA hBinf hB => ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hBinf.nonempty
    exact not_basis_of_private ha (hpriv a (hBA ha)) hB.succ
  · rintro ⟨B, hBA, hBinf, hB⟩
    obtain ⟨a, ha⟩ := hBinf.nonempty
    exact not_basis_of_private ha (hpriv a (hBA ha)) hB
