-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.basis_energy_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:55:46.622313+00:00
-- url     : https://prove2.me/submissions/55a639e5-640b-4d5c-882f-1956d51f627f

import Definitions.hex_de.hex_e0.Def_PauliMixedness_Randomized_QuantumModel

open PauliMixedness.Randomized

namespace PMAux.LV

def wordOf {N : ℕ} (P : Setting N) (S : Finset (Fin N)) : Word N :=
  fun j => if j ∈ S then ⟨(P j).val + 1, by omega⟩ else 0

lemma mem_iff {N : ℕ} (P : Setting N) (S : Finset (Fin N)) (j : Fin N) :
    j ∈ S ↔ wordOf P S j ≠ 0 := by
  unfold wordOf
  by_cases h : j ∈ S
  · simp only [h, if_true, true_iff]
    intro h0
    have := congrArg Fin.val h0
    simp at this
  · simp [h]

lemma wordOf_inj {N : ℕ} (P : Setting N) : Function.Injective (wordOf P) := by
  intro S T h
  ext j
  rw [mem_iff P S j, mem_iff P T j, h]

lemma wordOf_eq_zero {N : ℕ} (P : Setting N) (S : Finset (Fin N)) :
    wordOf P S = (fun _ => 0) ↔ S = ∅ := by
  constructor
  · intro h
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    exact (mem_iff P S j).1 hj (by rw [h])
  · intro h; subst h; funext j; simp [wordOf]

end PMAux.LV

open PMAux.LV in
theorem solution (N : ℕ) (ρ : Operator N) (P : Setting N) :
    (∑ S : Finset (Fin N), if S = ∅ then 0 else basisCoeff ρ P S ^ 2) ≤ totalPauliEnergy ρ := by
  classical
  set g : Word N → ℝ := fun Q => if Q = (fun _ => 0) then 0 else pauliCoeff ρ Q ^ 2 with hg
  have h1 : ∀ S : Finset (Fin N),
      (if S = ∅ then 0 else basisCoeff ρ P S ^ 2) = g (wordOf P S) := by
    intro S
    simp only [hg, wordOf_eq_zero]
    rfl
  rw [Finset.sum_congr rfl (fun S _ => h1 S)]
  rw [← Finset.sum_image (f := g) (fun S _ T _ h => wordOf_inj P h)]
  unfold totalPauliEnergy
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro Q _ _
  simp only [hg]
  split_ifs <;> positivity
