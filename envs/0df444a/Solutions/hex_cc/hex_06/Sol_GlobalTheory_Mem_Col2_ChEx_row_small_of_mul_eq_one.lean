-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ChEx.row_small_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:38:15.215803+00:00
-- url     : https://prove2.me/submissions/878d36f9-d317-489e-ae2e-eb6e606718f7

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct

theorem solution {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} (l : Fin n) (M N : Matrix (Fin n) (Fin n) (P.adicCompletion E))
    (hMN : M * N = 1) (hN : ∀ i j, Valued.v (N i j) ≤ 1) (hM : ∀ j, j ≠ l → Valued.v (M l j) < 1)
    (hl : Valued.v (M l l) = 1) (j : Fin n) (hj : j ≠ l) : Valued.v (N l j) < 1 := by
  have h1 : (M * N) l j = 0 := by
    rw [hMN]; simp [hj.symm]
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at h1
  have h2 : M l l * N l j = -(∑ k ∈ Finset.univ.erase l, M l k * N k j) :=
    eq_neg_of_add_eq_zero_left h1
  have h3 : Valued.v (∑ k ∈ Finset.univ.erase l, M l k * N k j) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro k hk
    rw [map_mul]
    have hkl : k ≠ l := Finset.ne_of_mem_erase hk
    calc Valued.v (M l k) * Valued.v (N k j) ≤ Valued.v (M l k) * 1 :=
          mul_le_mul_right (hN k j) _
      _ = Valued.v (M l k) := mul_one _
      _ < 1 := hM k hkl
  have h4 : Valued.v (M l l * N l j) < 1 := by
    rw [h2, Valuation.map_neg]; exact h3
  rwa [map_mul, hl, one_mul] at h4
