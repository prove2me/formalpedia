-- Prove2me | solution 1 for ReferencePricing.LossAversion.remark2_value_monotone
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T21:21:25.104575+00:00
-- url     : https://prove2.me/submissions/a1f7240e-e20c-4943-b40d-6f3e0e55bee9

import Mathlib
import Definitions.hex_12.hex_e4.Def_RobustBooking_Shared_value
import Definitions.hex_d1.hex_c5.Def_RobustBooking_Shared_Assumptions
open RobustBooking.Shared

lemma rp_refPath_mem {pbar α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {r₀ : ℝ}
    (hr : r₀ ∈ Set.Icc (0 : ℝ) pbar) (p : ℕ → ℝ) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) pbar) :
    ∀ t, refPath α r₀ p t ∈ Set.Icc (0 : ℝ) pbar := by
  intro t
  induction t with
  | zero => simpa [refPath] using hr
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hp n
    simp only [refPath, Set.mem_Icc]
    constructor
    · nlinarith
    · nlinarith

lemma rp_refPath_mono {α : ℝ} (hα₀ : 0 ≤ α) {r₀ r₁ : ℝ} (h : r₀ ≤ r₁) (p : ℕ → ℝ) :
    ∀ t, refPath α r₀ p t ≤ refPath α r₁ p t := by
  intro t
  induction t with
  | zero => simpa [refPath] using h
  | succ n ih =>
    simp only [refPath]
    nlinarith

theorem solution (pbar α β : ℝ) (d : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA1 : Assumption1 pbar d R) :
    MonotoneOn (value (profit d R) α β pbar) (Set.Icc (0 : ℝ) pbar) := by
  obtain ⟨M, hM⟩ := hA1.bounded
  have hgeo : Summable (fun t : ℕ => β ^ t * (pbar * M)) :=
    (summable_geometric_of_lt_one hβ₀.le hβ₁).mul_right _
  -- each discounted term lies in [0, β^t * pbar * M]
  have hterm : ∀ r₀ ∈ Set.Icc (0 : ℝ) pbar, ∀ p : ℕ → Set.Icc (0 : ℝ) pbar, ∀ t,
      0 ≤ β ^ t * profit d R (p t) (refPath α r₀ (fun s => (p s : ℝ)) t) ∧
      β ^ t * profit d R (p t) (refPath α r₀ (fun s => (p s : ℝ)) t) ≤ β ^ t * (pbar * M) := by
    intro r₀ hr p t
    have hrt := rp_refPath_mem hα₀ hα₁ hr (fun s => (p s : ℝ)) (fun s => (p s).2) t
    have hpt := (p t).2
    have hD0 := hA1.nonneg _ hpt _ hrt
    have hDM := hM _ hpt _ hrt
    have hb : 0 ≤ β ^ t := pow_nonneg hβ₀.le t
    unfold profit
    constructor
    · exact mul_nonneg hb (mul_nonneg hpt.1 hD0)
    · apply mul_le_mul_of_nonneg_left _ hb
      exact mul_le_mul hpt.2 hDM hD0 hpbar.le
  intro r₀ hr₀ r₁ hr₁ h
  unfold value
  apply ciSup_mono
  · refine ⟨∑' t : ℕ, β ^ t * (pbar * M), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact Summable.tsum_le_tsum (fun t => (hterm r₁ hr₁ p t).2)
      (Summable.of_nonneg_of_le (fun t => (hterm r₁ hr₁ p t).1) (fun t => (hterm r₁ hr₁ p t).2) hgeo)
      hgeo
  · intro p
    refine Summable.tsum_le_tsum (fun t => ?_)
      (Summable.of_nonneg_of_le (fun t => (hterm r₀ hr₀ p t).1) (fun t => (hterm r₀ hr₀ p t).2) hgeo)
      (Summable.of_nonneg_of_le (fun t => (hterm r₁ hr₁ p t).1) (fun t => (hterm r₁ hr₁ p t).2) hgeo)
    have hpt := (p t).2
    have h0 := rp_refPath_mem hα₀ hα₁ hr₀ (fun s => (p s : ℝ)) (fun s => (p s).2) t
    have h1 := rp_refPath_mem hα₀ hα₁ hr₁ (fun s => (p s : ℝ)) (fun s => (p s).2) t
    have hle := rp_refPath_mono hα₀ h (fun s => (p s : ℝ)) t
    have hD := hA1.monotone_ref _ hpt h0 h1 hle
    unfold profit
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hpt.1) (pow_nonneg hβ₀.le t)
