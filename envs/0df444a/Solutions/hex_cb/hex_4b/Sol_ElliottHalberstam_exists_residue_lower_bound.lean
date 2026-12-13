-- Prove2me | solution 1 for ElliottHalberstam.exists_residue_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:48.453846+00:00
-- url     : https://prove2.me/submissions/33bad2a8-29c6-49f1-b3d3-23a024b02c6e

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication
import Theorems.hex_f5.hex_cd.Thm_ElliottHalberstam_half_le_residue_mul
import Theorems.hex_dd.hex_09.Thm_ElliottHalberstam_exists_nat_pow_le
import Theorems.hex_2e.hex_e7.Thm_ElliottHalberstam_le_of_half_le

section
open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

theorem differentiable_zetaEntire : Differentiable ℂ zetaEntire :=
  differentiable_LFunctionTrivChar₁ 1

theorem zetaEntire_one : zetaEntire 1 = 1 := by
  simp [zetaEntire]

theorem zetaEntire_of_ne {s : ℂ} (hs : s ≠ 1) : zetaEntire s = (s - 1) * riemannZeta s := by
  rw [zetaEntire, LFunctionTrivChar₁, Function.update_of_ne hs, LFunctionTrivChar,
    LFunction_modOne_eq]

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution :
    ∃ C > (0 : ℝ), ∀ (a : ArithmeticFunction ℂ), (∀ n, 0 ≤ a n) → a 1 = 1 →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable ↗a s) →
      ∀ (P : ℂ → ℂ), Differentiable ℂ P →
      (∀ s : ℂ, 1 < s.re → LSeries ↗a s = riemannZeta s * P s) →
      ∀ (lam B0 : ℝ), 0 ≤ lam → P 1 = lam → 1 ≤ B0 → lam ≤ B0 →
      (∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖P s‖ ≤ B0) →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (riemannZeta β * P β).re ≤ 0 →
      1 - β ≤ C * B0 ^ (8 * (1 - β)) * lam := by
  obtain ⟨Cz, hCz⟩ := (isCompact_sphere (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
    differentiable_zetaEntire.continuous.continuousOn
  have hCz0 : 0 ≤ Cz := (norm_nonneg _).trans (hCz (2 + (3 / 2 : ℝ)) (by
    rw [mem_sphere_iff_norm]; simp))
  set K : ℝ := 2 * (Cz + 1) with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  refine ⟨96 * K, by positivity, fun a ha ha1 hsum P hP hL lam B0 hlam hP1 hB01 hlamB hPB β hβ hβ1
    hneg ↦ ?_⟩
  -- the entire function `H`
  set g : ℂ → ℂ := fun s ↦ zetaEntire s * P s with hg
  have hgd : Differentiable ℂ g := differentiable_zetaEntire.mul hP
  have hg1 : g 1 = lam := by rw [hg]; simp only; rw [zetaEntire_one, one_mul, hP1]
  set H : ℂ → ℂ := dslope g 1 with hH
  have hHd : Differentiable ℂ H := by
    rw [← differentiableOn_univ, hH, Complex.differentiableOn_dslope Filter.univ_mem,
      differentiableOn_univ]
    exact hgd
  have hHne : ∀ s : ℂ, s ≠ 1 → H s = riemannZeta s * P s - lam / (s - 1) := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [hH, dslope_of_ne _ hs, slope_def_field, hg1, hg]
    simp only
    rw [zetaEntire_of_ne hs]
    field_simp
  -- the real coefficients
  set a' : ℕ → ℝ := fun n ↦ (a n).re with ha'
  have hcoe : (fun n ↦ ((a' n : ℝ) : ℂ)) = ↗a := by
    funext n
    refine Complex.ext (by simp [ha']) ?_
    have := (Complex.nonneg_iff.mp (ha n)).2
    simp [ha', ← this]
  have ha'0 : ∀ n, 0 ≤ a' n := fun n ↦ (Complex.nonneg_iff.mp (ha n)).1
  have ha'1 : 1 ≤ a' 1 := by rw [ha']; simp [ha1]
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ ((a' n : ℝ) : ℂ)) ≤ 1 := by
    rw [hcoe]
    exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦
      hsum y (by simpa using (by exact_mod_cast hy : (1 : ℝ) < y))
  have hFH : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ ((a' n : ℝ) : ℂ)) s = H s + lam / (s - 1) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; simp at hs
    rw [hcoe, hL s hs, hHne s hs1]; ring
  have hB0 : (0 : ℝ) ≤ B0 := by linarith
  have hHB : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖H s‖ ≤ K * B0 := by
    intro s hs
    have hn : ‖s - 2‖ = 3 / 2 := by rwa [mem_sphere_iff_norm] at hs
    have hs1' : (1 : ℝ) / 2 ≤ ‖s - 1‖ := by
      have h := norm_sub_norm_le (s - 2) (-1 : ℂ)
      have e : s - 2 - -1 = s - 1 := by ring
      rw [e, hn, norm_neg, norm_one] at h
      linarith
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs1'; simp at hs1'; linarith
    rw [hH, dslope_of_ne _ hs1, slope_def_field, hg1, norm_div]
    have hnum : ‖g s - (lam : ℂ)‖ ≤ Cz * B0 + B0 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [hg]; simp only; rw [norm_mul]
        exact mul_le_mul (hCz s hs) (hPB s hs) (norm_nonneg _) hCz0
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam]; exact hlamB
    rw [div_le_iff₀ (by linarith)]
    have : (Cz * B0 + B0) ≤ K * B0 * (1 / 2) := by rw [hK]; ring_nf; linarith
    calc ‖g s - (lam : ℂ)‖ ≤ K * B0 * (1 / 2) := hnum.trans this
      _ ≤ K * B0 * ‖s - 1‖ := mul_le_mul_of_nonneg_left hs1' (by positivity)
  have hβne : (β : ℂ) ≠ 1 := by
    intro h; have : β = 1 := by exact_mod_cast h
    linarith
  have hnegH : (H β).re ≤ lam / (1 - β) := by
    rw [hHne _ hβne, Complex.sub_re]
    have e : ((lam : ℂ) / ((β : ℂ) - 1)).re = -(lam / (1 - β)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [← neg_sub 1 β, div_neg]
    rw [e]; linarith
  have hKB : 1 ≤ K * B0 := one_le_mul_of_one_le_of_one_le hK1 hB01
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_nat_pow_le hKB
  have hmain := half_le_residue_mul ha'0 ha'1 habs hHd hlam hFH hHB hβ hβ1 hnegH hM1 hM2
  have hd : 0 < 1 - β := by linarith
  have hd8 : 1 - β ≤ 1 / 8 := by linarith
  rw [show (2 : ℝ) - β = 1 + (1 - β) by ring] at hmain
  have hfin := le_of_half_le hd hd8 hlam hKB hM3 hmain
  refine hfin.trans ?_
  have hpow : (8 * (K * B0)) ^ (8 * (1 - β)) ≤ 8 * K * B0 ^ (8 * (1 - β)) := by
    rw [show 8 * (K * B0) = 8 * K * B0 by ring,
      Real.mul_rpow (by positivity) hB0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB0 _)
    calc (8 * K) ^ (8 * (1 - β)) ≤ (8 * K) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 8 * K := Real.rpow_one _
  calc 12 * (8 * (K * B0)) ^ (8 * (1 - β)) * lam
      ≤ 12 * (8 * K * B0 ^ (8 * (1 - β))) * lam := by gcongr
    _ = 96 * K * B0 ^ (8 * (1 - β)) * lam := by ring
