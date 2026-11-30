-- Prove2me | solution 1 for LeeYangGap.SpectralGap.trotter_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:17:38.805773+00:00
-- url     : https://prove2.me/submissions/5b2538a0-def4-4794-a518-1a9d3dd143ec

import Mathlib
import Definitions.hex_fc.hex_60.Def_LeeYangGap_SpectralGap_Analytic
import Theorems.hex_19.hex_e9.Thm_LeeYangGap_SpectralGap_moment_comparison
import Theorems.hex_8f.hex_1c.Thm_LeeYangGap_SpectralGap_moment_bounds
import Theorems.hex_7f.hex_06.Thm_LeeYangGap_SpectralGap_trotterConnected_eq_moments
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (hS : S.Nonempty) (M : ℕ) (hM : 2 ≤ M) (k : ℕ) (hk : 1 ≤ k) (hkM : k < M)
    (hε : stepSize β M * gamma B h ≤ 1/2)
    (hCT : cT B h β * stepSize β M ≤ 1) :
    ‖connected B h β S (k * stepSize β M) - trotterConnected B h β M S k‖ ≤
      cT B h β * stepSize β M := by
  obtain ⟨h2, h1⟩ := moment_comparison hn B hLY h hh β hβ S hS M hM k hk hkM hε hCT
  obtain ⟨hm1, -, ht1, -⟩ := moment_bounds hn B hLY h hh β hβ S hS M (by omega)
  rw [trotterConnected_eq_moments B h β M S k hk hkM]
  unfold connected
  set b := 16 * (β * (gamma B h)^2 + weight B) * stepSize β M
  set G2 := twoPoint (fieldHamiltonian B h) (zProduct S) (zProduct S) β (k * stepSize β M)
  set G1 := mean (fieldHamiltonian B h) (zProduct S) β
  set E2 := trotterMomentTwo B h β M S k
  set E1 := trotterMomentOne B h β M S
  have key : G2 - G1 ^ 2 - (E2 - E1 ^ 2) = (G2 - E2) - (G1 + E1) * (G1 - E1) := by ring
  rw [key]
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) h1
  calc ‖(G2 - E2) - (G1 + E1) * (G1 - E1)‖ ≤ ‖G2 - E2‖ + ‖G1 + E1‖ * ‖G1 - E1‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ b + 2 * b := by
        have h12 : ‖G1 + E1‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
        have := mul_le_mul h12 h1 (norm_nonneg _) (by norm_num)
        linarith
    _ = cT B h β * stepSize β M := by simp only [b, cT]; ring
