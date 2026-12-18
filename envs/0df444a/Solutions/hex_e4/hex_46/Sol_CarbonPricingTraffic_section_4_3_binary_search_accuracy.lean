-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_binary_search_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:20:29.329733+00:00
-- url     : https://prove2.me/submissions/633b210e-98a0-49d4-ac62-8bb2d6cce3e4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_2b.hex_c5.Thm_CarbonPricingTraffic_section_4_3_minimal_price_strictly_monotone
import Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g1 : N.Path → ℝ) :
    (∀ (t₁ t₂ : ℝ), ∀ x₁ ∈ N.WE1 τ g1 t₁, ∀ x₂ ∈ N.WE1 τ g1 t₂,
      μ * |N.G1 g1 x₂ - N.G1 g1 x₁| ≤ (∑ ip, g1 ip ^ 2) * |t₂ - t₁|) ∧
    ∀ (B t₀ : ℝ), 0 ≤ t₀ → (∃ x ∈ N.WE1 τ g1 t₀, N.G1 g1 x ≤ B) →
      ∃ ts : ℝ, 0 ≤ ts ∧ ts ≤ t₀ ∧
        (∀ t, ts ≤ t → ∀ x ∈ N.WE1 τ g1 t, N.G1 g1 x ≤ B) ∧
        (∀ t, 0 ≤ t → t < ts → ∀ x ∈ N.WE1 τ g1 t, B < N.G1 g1 x) ∧
        (0 < ts → ∀ t, ∀ x ∈ N.WE1 τ g1 t, μ * |N.G1 g1 x - B| ≤ (∑ ip, g1 ip ^ 2) * |t - ts|) := by
  have hstrict : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x hx y hy hxy
    have hpos : 0 < ∑ ip, (x ip - y ip) ^ 2 := by
      obtain ⟨ip, hip⟩ := Function.ne_iff.1 hxy
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨ip, Finset.mem_univ _, by have := sub_ne_zero.2 hip; positivity⟩
    exact lt_of_lt_of_le (mul_pos hμ hpos) (hsm x hx y hy)
  have hA : ∀ (t₁ t₂ : ℝ), ∀ x₁ ∈ N.WE1 τ g1 t₁, ∀ x₂ ∈ N.WE1 τ g1 t₂,
      μ * |N.G1 g1 x₂ - N.G1 g1 x₁| ≤ (∑ ip, g1 ip ^ 2) * |t₂ - t₁| := by
    intro t₁ t₂ x₁ hx₁ x₂ hx₂
    have L := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm (fun (_ : Unit) => g1)
      (fun _ => t₁) (fun _ => t₂) x₁ x₂ hx₁ hx₂).1
    have e : ∑ j : Unit, ((fun _ => t₂) j - (fun _ => t₁) j) *
        (Inst.totalExt (Inst.constExt fun _ => g1) j x₂ -
          Inst.totalExt (Inst.constExt fun _ => g1) j x₁) =
        (t₂ - t₁) * (N.G1 g1 x₂ - N.G1 g1 x₁) := by
      rw [Fintype.sum_unique (fun j : Unit => ((fun _ => t₂) j - (fun _ => t₁) j) *
        (Inst.totalExt (Inst.constExt fun _ => g1) j x₂ -
          Inst.totalExt (Inst.constExt fun _ => g1) j x₁))]
      rfl
    rw [e] at L
    set S := ∑ ip, (x₂ ip - x₁ ip) ^ 2
    set K := ∑ ip, g1 ip ^ 2
    set D := N.G1 g1 x₂ - N.G1 g1 x₁ with hD
    have eD : D = ∑ ip, g1 ip * (x₂ ip - x₁ ip) := by
      rw [hD]; unfold Inst.G1; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hCS : D ^ 2 ≤ K * S := by rw [eD]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : -((t₂ - t₁) * D) ≤ |t₂ - t₁| * |D| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h2 : μ * D ^ 2 ≤ K * (|t₂ - t₁| * |D|) := by
      calc μ * D ^ 2 ≤ μ * (K * S) := mul_le_mul_of_nonneg_left hCS hμ.le
        _ = K * (μ * S) := by ring
        _ ≤ K * (-((t₂ - t₁) * D)) := mul_le_mul_of_nonneg_left L hK
        _ ≤ K * (|t₂ - t₁| * |D|) := mul_le_mul_of_nonneg_left h1 hK
    have hDsq : D ^ 2 = |D| * |D| := by rw [abs_mul_abs_self D]; ring
    rcases (abs_nonneg D).lt_or_eq with hpos | hz
    · have : μ * |D| * |D| ≤ K * |t₂ - t₁| * |D| := by
        have := h2; rw [hDsq] at this; linarith
      exact le_of_mul_le_mul_right this hpos
    · rw [← hz]; simp only [mul_zero]; exact mul_nonneg hK (abs_nonneg _)
  refine ⟨hA, fun B t₀ ht₀ hB => ?_⟩
  obtain ⟨ts, h0, hle, habove, hbelow, hbind⟩ :=
    section_4_3_minimal_price_strictly_monotone N τ hτ hstrict g1 B t₀ ht₀ hB
  obtain ⟨xf, hWE, -⟩ :=
    (section_4_3_strictly_monotone_equilibrium_map N τ hτ hstrict (fun (_ : Unit) => g1)).1
  have hmem : xf (fun _ => ts) ∈ N.WE1 τ g1 ts := by
    have : N.WE1 τ g1 ts = {xf (fun _ => ts)} := hWE (fun _ => ts)
    rw [this]; rfl
  refine ⟨ts, h0, hle, habove, hbelow, fun hpos t x hx => ?_⟩
  have := hA ts t _ hmem x hx
  rw [hbind hpos _ hmem] at this
  exact this
