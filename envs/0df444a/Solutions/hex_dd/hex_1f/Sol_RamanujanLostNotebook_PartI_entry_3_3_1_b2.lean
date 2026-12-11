-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_3_1_b2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T20:39:14.016667+00:00
-- url     : https://prove2.me/submissions/152e068f-da2f-4ea1-a2b5-c50c389be558

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_e8.hex_7e.Def_RNotes_P2M_PartI_entry_3_3_1_b2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_3_1_b2`

Title: Cubic radical identity b2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 94.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ((ch03CubicReal q) ≠ 0) ∧
    (ch03CubicConverges ((ch03SignedRoot q) : ℂ)) ∧
    ((q * (((thetaPsi ((q : ℂ) ^ 3))).re ^ 4)) ≠ 0) ∧
    (Summable (fun j : ℕ => (q : ℂ) ^ (j * (j + 1) / 2))) ∧
    (Summable (fun j : ℕ => ((q : ℂ) ^ 3) ^ (j * (j + 1) / 2))) ∧
    (1 / ch03CubicReal q = Real.rpow ((thetaPsi (q : ℂ)).re ^ 4 / (q * (thetaPsi ((q : ℂ) ^ 3)).re ^ 4) - 1) (1 / 3 : ℝ)) := by
  set r : ℝ := ch03SignedRoot q with hrdef
  have hr0 : 0 < r := by
    rw [hrdef, signed_root_pos hq]
    exact Real.rpow_pos_of_pos hq _
  have hr1 : r < 1 := by
    rw [hrdef, signed_root_pos hq]
    have h := Real.rpow_lt_rpow hq.le hq1 (by norm_num : (0:ℝ) < 1/3)
    simpa using h
  have hcube : r^3 = q := by
    rw [hrdef, signed_root_pos hq]
    have h := Real.rpow_inv_natCast_pow (x := q) (n := 3) hq.le (by norm_num)
    simpa [one_div] using h
  have hrnorm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hr0c : (r : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hr0
  set u : ℝ := ch03CubicReal q with hu_def
  have hu : ch03Cubic (r : ℂ) = (u : ℂ) := by
    rw [hu_def]
    unfold ch03CubicReal
    rw [hrdef]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact d2_ch03Cubic_im_zero hr0 hr1
  have hGne : ch03Cubic (r : ℂ) ≠ 0 := (entry_3_3_1_b1 (r : ℂ) hrnorm hr0c).1
  have hreal_ne : ch03CubicReal q ≠ 0 := by
    intro h
    apply hGne
    rw [hu, hu_def, h, Complex.ofReal_zero]
  have hconv : ch03CubicConverges ((ch03SignedRoot q) : ℂ) := by
    rw [← hrdef]
    exact (entry_3_3_1_b1 (r : ℂ) hrnorm hr0c).2.1
  have hqnorm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]; exact hq1
  have hq3norm : ‖((q : ℂ) ^ 3)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hqnorm (by norm_num)
  have hpsi_q3_pos : 0 < (thetaPsi ((q : ℂ)^3)).re := by
    have harg : (q:ℂ)^3 = ((q^3 : ℝ) : ℂ) := by push_cast; ring
    have hsum : thetaPsi ((q^3:ℝ):ℂ) = ((∑' n : ℕ, (q^3)^(n*(n+1)/2) : ℝ) : ℂ) := by
      simp only [thetaPsi, Complex.ofReal_tsum, Complex.ofReal_pow]
    rw [harg, hsum, Complex.ofReal_re]
    have hsummable : Summable (fun n : ℕ => (q^3)^(n*(n+1)/2)) :=
      b2_summable_real (q^3) (pow_pos hq 3) (pow_lt_one₀ hq.le hq1 (by norm_num))
    exact hsummable.tsum_pos (fun n => by positivity) 0 (by simp)
  have hconj3 : q * ((thetaPsi ((q : ℂ) ^ 3)).re ^ 4) ≠ 0 := by
    apply mul_ne_zero (ne_of_gt hq)
    exact pow_ne_zero 4 (ne_of_gt hpsi_q3_pos)
  have hS1 : Summable (fun j : ℕ => (q : ℂ) ^ (j * (j + 1) / 2)) :=
    b2_summable_thetaPsi (q : ℂ) hqnorm
  have hS2 : Summable (fun j : ℕ => ((q : ℂ) ^ 3) ^ (j * (j + 1) / 2)) :=
    b2_summable_thetaPsi ((q : ℂ)^3) hq3norm
  have hB := b2_B2 (r : ℂ) hrnorm hr0c
  have hq3c : ((r : ℂ) ^ 3) = (q : ℂ) := by
    calc ((r : ℂ) ^ 3) = ((r^3 : ℝ) : ℂ) := by push_cast; ring
      _ = (q : ℂ) := by rw [hcube]
  have hq9c : ((r : ℂ) ^ 9) = ((q : ℂ) ^ 3) := by
    have h9 : r^9 = q^3 := by rw [show r^9 = (r^3)^3 by ring, hcube]
    calc ((r : ℂ) ^ 9) = ((r^9 : ℝ) : ℂ) := by push_cast; ring
      _ = ((q^3 : ℝ) : ℂ) := by rw [h9]
      _ = ((q : ℂ) ^ 3) := by push_cast; ring
  rw [hq9c, hq3c, hu] at hB
  have hP1 : thetaPsi (q : ℂ) = (((thetaPsi (q : ℂ)).re : ℝ) : ℂ) :=
    b2_thetaPsi_real q
  have hP3 : thetaPsi ((q : ℂ)^3) = (((thetaPsi ((q : ℂ)^3)).re : ℝ) : ℂ) := by
    have harg : (q:ℂ)^3 = ((q^3 : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    exact b2_thetaPsi_real (q^3)
  rw [hP1, hP3] at hB
  have hB_real : (1 + u^3) * q * (thetaPsi ((q : ℂ)^3)).re^4 =
      u^3 * (thetaPsi (q : ℂ)).re^4 := by
    have h' : ((((1 + u^3) * q * (thetaPsi ((q : ℂ)^3)).re^4 : ℝ)) : ℂ) =
        (((u^3 * (thetaPsi (q : ℂ)).re^4 : ℝ)) : ℂ) := by
      push_cast at hB ⊢
      exact hB
    exact Complex.ofReal_inj.mp h'
  have hden : q * (thetaPsi ((q : ℂ)^3)).re^4 ≠ 0 := by
    apply mul_ne_zero (ne_of_gt hq)
    exact pow_ne_zero 4 (ne_of_gt hpsi_q3_pos)
  have hP1_pos : 0 < (thetaPsi (q : ℂ)).re := by
    have harg : (q:ℂ) = ((q : ℝ) : ℂ) := rfl
    have hsum : thetaPsi ((q:ℝ):ℂ) = ((∑' n : ℕ, (q)^(n*(n+1)/2) : ℝ) : ℂ) := by
      simp only [thetaPsi, Complex.ofReal_tsum, Complex.ofReal_pow]
    rw [harg, hsum, Complex.ofReal_re]
    exact (b2_summable_real q hq hq1).tsum_pos (fun n => by positivity) 0 (by simp)
  have hmain : 1 / ch03CubicReal q =
      Real.rpow ((thetaPsi (q : ℂ)).re ^ 4 / (q * (thetaPsi ((q : ℂ) ^ 3)).re ^ 4) - 1) (1 / 3 : ℝ) := by
    have hu_pos : 0 < u := by
      rw [hu_def]
      exact (cubic_product_real_signs hq hq1).1
    have hinv3 : (1/u)^3 = (thetaPsi (q : ℂ)).re^4 / (q * (thetaPsi ((q : ℂ)^3)).re^4) - 1 := by
      have h := hB_real
      field_simp [hden, ne_of_gt hu_pos] at h ⊢
      linear_combination h
    have hinv_pos : 0 < (thetaPsi (q : ℂ)).re^4 / (q * (thetaPsi ((q : ℂ)^3)).re^4) - 1 := by
      rw [← hinv3]
      positivity
    rw [show 1 / ch03CubicReal q = 1/u by rw [hu_def]]
    rw [← hinv3]
    have h := Real.rpow_inv_natCast_pow (x := (1/u)^3) (n := 3)
      (by positivity) (by norm_num)
    have h1 : 0 ≤ ((1/u)^3) ^ ((3:ℝ)⁻¹) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ 1/u := by positivity
    have heq : ((1/u)^3) ^ ((3:ℝ)⁻¹) = 1/u :=
      (pow_left_inj₀ h1 h2 (by norm_num : (3:ℕ) ≠ 0)).mp h
    simpa [one_div] using heq.symm
  exact ⟨hreal_ne, hconv, hconj3, hS1, hS2, hmain⟩

