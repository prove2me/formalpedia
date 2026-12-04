-- Prove2me | solution 1 for NetworkSumSecure.Solvability.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:49:32.888154+00:00
-- url     : https://prove2.me/submissions/d0920b86-ab1d-4623-9356-4df8a533b37b

import Mathlib
import Definitions.hex_60.hex_8b.Def_NetworkSumSecure_Solvability_algorithm
import Definitions.hex_f7.hex_2c.Def_NetworkSumSecure_Solvability_Supplement_path_starts
import Theorems.hex_8a.hex_f3.Thm_NetworkSumSecure_Solvability_Supplement_theorem_2

section
open Classical
open scoped BigOperators

namespace NetworkSumSecure.Solvability.Supplement

theorem chk_theorem_4 {V E U : Type} [Fintype V] [Fintype E] [Fintype U]
    (N : Network V E U) (r : ℕ) (hpaths : HasPaths N (r + 1)) :
    ∃ Qmax : Fin (r + 1) → UserPath N,
      EdgeDisjoint Qmax ∧
      (∀ Q : Fin (r + 1) → UserPath N, EdgeDisjoint Q →
        (startSet Q).card ≤ (startSet Qmax).card) ∧
      (∀ (F : Type) [Field F] [Fintype F],
        ∀ (z : U → ℕ) (C : LocalCode N F z) (φ : Decoder N F),
          Feasible C φ r →
            (r + 1 : ℤ) - ((startSet Qmax).card : ℤ) ≤ ∑ i, (z i : ℤ)) ∧
      (∀ (F : Type) [Field F] [Fintype F],
        fieldThreshold (E := E) (U := U) r ≤ Fintype.card F →
          ∃ (z : U → ℕ) (C : LocalCode N F z) (φ : Decoder N F),
            Feasible C φ r ∧
              (∑ i, (z i : ℤ)) = (r + 1 : ℤ) - ((startSet Qmax).card : ℤ)) := by
  classical
  -- the number of paths is the sum of the path counts over the start set
  have hsum : ∀ Q : Fin (r + 1) → UserPath N,
      ∑ i ∈ startSet Q, pathCount Q i = r + 1 := by
    intro Q
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (r + 1))))
      (t := startSet Q) (f := fun j => (Q j).start)
      (fun j _ => by unfold startSet; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h.symm
    unfold pathCount
    congr
  have hpos : ∀ Q : Fin (r + 1) → UserPath N, ∀ i ∈ startSet Q, 1 ≤ pathCount Q i := by
    intro Q i hi
    unfold startSet at hi
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    unfold pathCount
    exact Finset.card_pos.mpr ⟨j, by simpa using hj⟩
  have hzero : ∀ Q : Fin (r + 1) → UserPath N, ∀ i, i ∉ startSet Q → pathCount Q i = 0 := by
    intro Q i hi
    unfold pathCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    apply hi
    unfold startSet
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩
  have hmax : ∃ Qmax : Fin (r + 1) → UserPath N, EdgeDisjoint Qmax ∧
      ∀ Q : Fin (r + 1) → UserPath N, EdgeDisjoint Q →
        (startSet Q).card ≤ (startSet Qmax).card := by
    let P : ℕ → Prop := fun n => ∃ Q : Fin (r + 1) → UserPath N, EdgeDisjoint Q ∧ (startSet Q).card = n
    have hb : ∀ n, P n → n ≤ Fintype.card U := by
      rintro n ⟨Q, -, rfl⟩
      exact Finset.card_le_univ _
    obtain ⟨Q0, hQ0⟩ := hpaths
    have h0 : P (startSet Q0).card := ⟨Q0, hQ0, rfl⟩
    have := Nat.findGreatest_spec (P := P) (hb _ h0) h0
    obtain ⟨Qm, hd, hc⟩ := this
    refine ⟨Qm, hd, fun Q hQ => ?_⟩
    rw [hc]
    have hQ' : P (startSet Q).card := ⟨Q, hQ, rfl⟩
    exact Nat.le_findGreatest (hb _ hQ') hQ'
  obtain ⟨Qm, hd, hm⟩ := hmax
  have hT := fun z => theorem_2 N r z
  refine ⟨Qm, hd, hm, ?_, ?_⟩
  · intro F _ _ z C φ hF
    obtain ⟨Q, hQ, hc⟩ := (hT z).1 F ⟨C, φ, hF⟩
    have h1 : r + 1 ≤ (startSet Q).card + ∑ i, z i := by
      calc r + 1 = ∑ i ∈ startSet Q, pathCount Q i := (hsum Q).symm
        _ ≤ ∑ i ∈ startSet Q, (1 + z i) := Finset.sum_le_sum (fun i _ => hc i)
        _ = (startSet Q).card + ∑ i ∈ startSet Q, z i := by
          rw [Finset.sum_add_distrib]; simp
        _ ≤ (startSet Q).card + ∑ i, z i :=
          Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) _
    have h2 := hm Q hQ
    have h3 : r + 1 ≤ (startSet Qm).card + ∑ i, z i := by omega
    have h4 : ((r : ℤ) + 1) ≤ ((startSet Qm).card : ℤ) + ∑ i, (z i : ℤ) := by exact_mod_cast h3
    omega
  · intro F _ _ hq
    let z : U → ℕ := fun i => pathCount Qm i - 1
    have hc : ∀ i, pathCount Qm i ≤ 1 + z i := fun i => by simp only [z]; omega
    obtain ⟨C, φ, hF⟩ := ((hT z).2 F hq).mpr ⟨Qm, hd, hc⟩
    refine ⟨z, C, φ, hF, ?_⟩
    have h1 : ∑ i, z i + (startSet Qm).card = r + 1 := by
      have hz : ∑ i, z i = ∑ i ∈ startSet Qm, z i := by
        refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)).symm
        simp only [z, hzero Qm i hi, Nat.zero_sub]
      rw [hz, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl (fun i hi => ?_)) (hsum Qm)
      have := hpos Qm i hi
      simp only [z]
      omega
    have h2 : (∑ i, (z i : ℤ)) + ((startSet Qm).card : ℤ) = (r : ℤ) + 1 := by exact_mod_cast h1
    omega

end NetworkSumSecure.Solvability.Supplement
end

theorem solution : type_of% @NetworkSumSecure.Solvability.Supplement.chk_theorem_4 := @NetworkSumSecure.Solvability.Supplement.chk_theorem_4
