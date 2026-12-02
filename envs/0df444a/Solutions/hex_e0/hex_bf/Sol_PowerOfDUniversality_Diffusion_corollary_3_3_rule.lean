-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.corollary_3_3_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:17:03.356182+00:00
-- url     : https://prove2.me/submissions/ba007fd7-cc79-4bc2-8fc0-b61501fea8d4

import Mathlib
import Theorems.hex_79.hex_57.Thm_PowerOfDUniversality_Diffusion_proposition_3_1_rule

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

open PowerOfDUniversality.Diffusion in
theorem solution (b : ℕ∞) (N : ℕ) (posJ posC posM : Mark → ℕ) (QJ QC QM : ℕ → ℕ)
    (hJ : IsOccupancy N b QJ) (hC : IsOccupancy N b QC) (hMJ : IsOccupancy N b QM)
    (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posJ (M r) ∧ posJ (M r) ≤ posC (M r) ∧
        posC (M r) ≤ posM (M r) ∧ posM (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (h0JC : ∀ m K, 1 ≤ m → (∀ i, K ≤ i → QJ i = 0 ∧ QC i = 0) →
      ∑ i ∈ Finset.Ico m K, QJ i ≤ ∑ i ∈ Finset.Ico m K, QC i)
    (h0CM : ∀ m K, 1 ≤ m → (∀ i, K ≤ i → QC i = 0 ∧ QM i = 0) →
      ∑ i ∈ Finset.Ico m K, QC i ≤ ∑ i ∈ Finset.Ico m K, QM i)
    (m K : ℕ) (hm : 1 ≤ m)
    (hK : ∀ i, K ≤ i → stateAfterRule b N posJ QJ M n i = 0 ∧
      stateAfterRule b N posC QC M n i = 0 ∧ stateAfterRule b N posM QM M n i = 0) :
    (∑ i ∈ Finset.Ico m K, (stateAfterRule b N posJ QJ M n i : ℤ)) -
        ∑ i ∈ Finset.Ico (m + 1) K, (stateAfterRule b N posM QM M n i : ℤ) +
        lossAfterRule b N posJ QJ M n - lossAfterRule b N posM QM M n ≤
      stateAfterRule b N posC QC M n m ∧
    (stateAfterRule b N posC QC M n m : ℤ) ≤
      (∑ i ∈ Finset.Ico m K, (stateAfterRule b N posM QM M n i : ℤ)) -
        ∑ i ∈ Finset.Ico (m + 1) K, (stateAfterRule b N posJ QJ M n i : ℤ) +
        lossAfterRule b N posM QM M n - lossAfterRule b N posJ QJ M n := by
  have hJC : ∀ m', 1 ≤ m' →
      ∑ i ∈ Finset.Ico m' K, stateAfterRule b N posJ QJ M n i + lossAfterRule b N posJ QJ M n ≤
      ∑ i ∈ Finset.Ico m' K, stateAfterRule b N posC QC M n i + lossAfterRule b N posC QC M n :=
    fun m' hm' => proposition_3_1_rule b N posJ posC QJ QC hJ hC M n
      (fun r h1 h2 => ⟨fun ha => by
        obtain ⟨a1, a2, a3, a4⟩ := (hM r h1 h2).1 ha; exact ⟨a1, a2, a3.trans a4⟩,
        (hM r h1 h2).2⟩) h0JC m' K hm' (fun i hi => ⟨(hK i hi).1, (hK i hi).2.1⟩)
  have hCM : ∀ m', 1 ≤ m' →
      ∑ i ∈ Finset.Ico m' K, stateAfterRule b N posC QC M n i + lossAfterRule b N posC QC M n ≤
      ∑ i ∈ Finset.Ico m' K, stateAfterRule b N posM QM M n i + lossAfterRule b N posM QM M n :=
    fun m' hm' => proposition_3_1_rule b N posC posM QC QM hC hMJ M n
      (fun r h1 h2 => ⟨fun ha => by
        obtain ⟨a1, a2, a3, a4⟩ := (hM r h1 h2).1 ha; exact ⟨a1.trans a2, a3, a4⟩,
        (hM r h1 h2).2⟩) h0CM m' K hm' (fun i hi => ⟨(hK i hi).2.1, (hK i hi).2.2⟩)
  have a1 := hJC m hm
  have a2 := hJC (m + 1) (by omega)
  have b1 := hCM m hm
  have b2 := hCM (m + 1) (by omega)
  by_cases hmK : m < K
  · have split : ∀ x : ℕ → ℕ, ∑ i ∈ Finset.Ico m K, x i = x m + ∑ i ∈ Finset.Ico (m + 1) K, x i :=
      fun x => Finset.sum_eq_sum_Ico_succ_bot hmK x
    rw [split (stateAfterRule b N posC QC M n)] at a1 b1
    push_cast [← Nat.cast_sum]
    constructor <;> omega
  · push Not at hmK
    have hE1 : Finset.Ico m K = ∅ := Finset.Ico_eq_empty (by omega)
    have hE2 : Finset.Ico (m + 1) K = ∅ := Finset.Ico_eq_empty (by omega)
    have hz : stateAfterRule b N posC QC M n m = 0 := (hK m hmK).2.1
    simp only [hE1, hE2, Finset.sum_empty] at a1 a2 b1 b2 ⊢
    rw [hz]
    constructor <;> omega
