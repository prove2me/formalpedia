-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_primal_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:20:03.713957+00:00
-- url     : https://prove2.me/submissions/d8c68694-8bb4-4451-8a28-377d161ba7a6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_6b.hex_0d.Thm_CarbonPricingTraffic_price_unit_rescaling_invariance
import Theorems.hex_83.hex_5f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_diminishing_steps_primal_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (M : ℝ) (hM : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ M)
    (c : ℝ) (hc : 0 < c) (hcC : c * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      xbar ∈ N.feasible ∧
      Φ xbar - Φ xstar ≤
        (∑ j, lam 0 j ^ 2 / w j + c ^ 2 * M * (1 + Real.log n)) / (2 * c * Real.sqrt n) ∧
      ∀ j, Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) / (c * Real.sqrt n) := by
  set s : J → ℝ := fun j => Real.sqrt (w j) with hs
  have hs0 : ∀ j, 0 < s j := fun j => Real.sqrt_pos.mpr (hw j)
  have hsne : ∀ j, s j ≠ 0 := fun j => (hs0 j).ne'
  have hss : ∀ j, s j * s j = w j := fun j => Real.mul_self_sqrt (hw j).le
  have hres := fun l => price_unit_rescaling_invariance N τ g s hsne l
  have hWE : ∀ l : J → ℝ, N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) l =
      N.WE τ (Inst.constExt g) (fun j => s j * l j) := by
    intro l
    have e : l = fun j => (s j * l j) / s j := funext fun j => by field_simp [hsne j]
    conv_lhs => rw [e]
    exact (hres _).1
  have hG : ∀ j x, Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x =
      s j * Inst.totalExt (Inst.constExt g) j x := (hres ls).2
  have hsl : ∀ l : J → ℝ, (fun j => s j * (l j / s j)) = l := fun l =>
    funext fun j => by field_simp [hsne j]
  intro n hn
  have h := section_7_multi_pollutant_trial_and_error_diminishing_steps_primal_rate N τ μ hμ hsm Φ hΦ
    (fun j ip => s j * g j ip) (fun j => s j * B j)
    (fun l => xs (fun j => s j * l j))
    (fun l hl => by
      rw [hWE]; exact hxs _ fun j => mul_nonneg (hs0 j).le (hl j))
    (fun j => ls j / s j) (fun j => div_nonneg (hls j) (hs0 j).le) xstar
    (by rw [hWE, hsl]; exact hxstar)
    (fun j => by rw [hG]; exact mul_le_mul_of_nonneg_left (hB j) (hs0 j).le)
    (fun j => by
      rw [hG]
      have e : ls j / s j * (s j * B j - s j * Inst.totalExt (Inst.constExt g) j xstar) =
          ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) := by
        field_simp [hsne j]
      rw [e]; exact hcs j)
    M
    (fun l hl => by
      have e : ∑ j, (Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j
          (xs (fun j => s j * l j)) - s j * B j) ^ 2 =
          ∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs (fun j => s j * l j)) - B j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [hG, ← hss j]; ring
      rw [e]; exact hM _ fun j => mul_nonneg (hs0 j).le (hl j))
    c hc
    (by
      have e : ∑ j, ∑ ip, (s j * g j ip) ^ 2 = ∑ j, w j * ∑ ip, g j ip ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ip _ => by rw [← hss j]; ring
      rw [e]; exact hcC)
    (fun k j => lam k j / s j) (fun j => div_nonneg (h0 j) (hs0 j).le)
    (fun k j => by
      simp only [hsl]
      rw [hG, hstep k j, ← max_div_div_right (hs0 j).le, zero_div]
      congr 1
      rw [← hss j]; field_simp [hsne j])
    n hn
  simp only [hsl, hG] at h
  simp only []
  obtain ⟨hf, hp, hv⟩ := h
  have e1 : ∑ j, (lam 0 j / s j) ^ 2 = ∑ j, lam 0 j ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => by rw [← hss j]; field_simp [hsne j]
  have e2 : ∑ j, (lam 0 j / s j - ls j / s j) ^ 2 = ∑ j, (lam 0 j - ls j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => by rw [← hss j]; field_simp [hsne j]
  rw [e1] at hp
  rw [e2] at hv
  refine ⟨hf, hp, fun j => ?_⟩
  have := hv j
  have e3 : Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j
      (fun ip => (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) /
        ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)) - B j) =
      s j * Inst.totalExt (Inst.constExt g) j
      (fun ip => (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) /
        ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)) - s j * B j := by
    rw [hs]; ring
  rw [e3]; exact this
