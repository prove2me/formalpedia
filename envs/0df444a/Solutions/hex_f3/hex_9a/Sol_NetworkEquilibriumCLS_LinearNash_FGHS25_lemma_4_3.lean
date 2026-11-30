-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:32.279033+00:00
-- url     : https://prove2.me/submissions/42382095-7142-4d6e-8abb-1d33cdbfb55f

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa

open NetworkEquilibriumCLS.LinearNash.FGHS25

theorem MSAux_absprod (u g : ℝ) (hu : |u| ≤ 1) (hg : |g| ≤ 0.01) : |u * g| ≤ 0.01 := by
  rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg g]

theorem MSAux_grid_mem (N : ℕ) (hN : 0 < N) (q : Fin (N + 1) × Fin (N + 1)) (k : Fin 2) :
    0 ≤ gridPt N q k ∧ gridPt N q k ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((q.1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp q.1.2
  have h2 : ((q.2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp q.2.2
  fin_cases k <;> simp [gridPt] <;> constructor <;>
    first | positivity | (rw [div_le_one hN']; assumption)

theorem MSAux_near (N : ℕ) (hN : 0 < N) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ i : Fin (N + 1), |t - (i : ℝ) / N| ≤ 1 / (N : ℝ) / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set k := ⌊t * N + 1 / 2⌋₊ with hk
  have hk1 : (k : ℝ) ≤ t * N + 1 / 2 := Nat.floor_le (by positivity)
  have hk2 : t * N + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
  have hkN : k < N + 1 := by
    have : (k : ℝ) < N + 1 := by nlinarith
    exact_mod_cast this
  refine ⟨⟨k, hkN⟩, ?_⟩
  rw [abs_le]
  constructor
  · rw [show t - (k : ℝ) / N = (t * N - k) / N by field_simp]
    rw [show -(1 / (N : ℝ) / 2) = (-(1 / 2)) / N by ring]
    exact div_le_div_of_nonneg_right (by linarith) hN'.le
  · rw [show t - (k : ℝ) / N = (t * N - k) / N by field_simp]
    rw [show (1 / (N : ℝ) / 2) = (1 / 2) / N by ring]
    exact div_le_div_of_nonneg_right (by linarith) hN'.le

theorem solution (N : ℕ) (hN : 0 < N) (Γ : ℝ) (hΓ : 0 < Γ)
    (A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ) (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ)
    (hA : ∀ q i, 0.4 ≤ A q i ∧ A q i ≤ 0.6) (hg : ∀ q i, -0.01 ≤ g q i ∧ g q i ≤ 0.01)
    (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    1 / 3 ≤ mesaMax N Γ A g x ∧ mesaMax N Γ A g x ≤ 2 / 3 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hl1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hN
  constructor
  · obtain ⟨i, hi⟩ := MSAux_near N hN (x 0) (hx 0).1 (hx 0).2
    obtain ⟨j, hj⟩ := MSAux_near N hN (x 1) (hx 1).1 (hx 1).2
    refine le_trans ?_ (Finset.le_sup' (fun q => mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x) (Finset.mem_univ (i, j)))
    have hu : |x 0 - gridPt N (i, j) 0| ≤ 1 / (N : ℝ) / 2 := by simpa [gridPt] using hi
    have hv : |x 1 - gridPt N (i, j) 1| ≤ 1 / (N : ℝ) / 2 := by simpa [gridPt] using hj
    have e1 := MSAux_absprod (x 0 - gridPt N (i, j) 0) (g (i, j) 0) (by linarith) (abs_le.mpr (hg _ 0))
    have e2 := MSAux_absprod (x 1 - gridPt N (i, j) 1) (g (i, j) 1) (by linarith) (abs_le.mpr (hg _ 1))
    rw [abs_le] at e1 e2 hu hv
    have a0 := hA (i, j) 0
    have a1 := hA (i, j) 1
    have a2 := hA (i, j) 2
    have a3 := hA (i, j) 3
    have a4 := hA (i, j) 4
    unfold mesa mPc mPr mPt mPl mPb
    refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
    · nlinarith
    · nlinarith [mul_nonneg hΓ.le (show 0 ≤ 1 / (N : ℝ) / 2 - (x 0 - gridPt N (i, j) 0) by linarith)]
    · nlinarith [mul_nonneg hΓ.le (show 0 ≤ 1 / (N : ℝ) / 2 - (x 1 - gridPt N (i, j) 1) by linarith)]
    · nlinarith [mul_nonneg hΓ.le (show 0 ≤ 1 / (N : ℝ) / 2 + (x 0 - gridPt N (i, j) 0) by linarith)]
    · nlinarith [mul_nonneg hΓ.le (show 0 ≤ 1 / (N : ℝ) / 2 + (x 1 - gridPt N (i, j) 1) by linarith)]
  · refine Finset.sup'_le _ _ (fun q _ => ?_)
    have p0 := MSAux_grid_mem N hN q 0
    have p1 := MSAux_grid_mem N hN q 1
    have e1 := MSAux_absprod (x 0 - gridPt N q 0) (g q 0)
      (abs_le.mpr ⟨by linarith [hx 0], by linarith [hx 0]⟩) (abs_le.mpr (hg _ 0))
    have e2 := MSAux_absprod (x 1 - gridPt N q 1) (g q 1)
      (abs_le.mpr ⟨by linarith [hx 1], by linarith [hx 1]⟩) (abs_le.mpr (hg _ 1))
    rw [abs_le] at e1 e2
    have a0 := hA q 0
    unfold mesa
    refine (min_le_left _ _).trans ?_
    unfold mPc
    linarith
