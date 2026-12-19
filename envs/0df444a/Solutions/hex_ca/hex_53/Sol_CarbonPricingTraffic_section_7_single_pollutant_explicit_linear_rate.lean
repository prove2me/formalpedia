-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_single_pollutant_explicit_linear_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:42:03.377903+00:00
-- url     : https://prove2.me/submissions/319e008e-15f9-4de7-9e9d-292bdb852c39

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_4e.hex_ca.Thm_CarbonPricingTraffic_section_7_single_pollutant_identifiability
import Theorems.hex_36.hex_0b.Thm_CarbonPricingTraffic_section_7_interior_trial_and_error_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst)
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 < Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g : Unit → N.Path → ℝ)
    (B : Unit → ℝ)
    (xs : (Unit → ℝ) → N.Flow) (hxs : ∀ l : Unit → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (hxspos : ∀ l : Unit → ℝ, (∀ j, 0 ≤ l j) → ∀ ip, 0 < xs l ip)
    (ls : Unit → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls) (hxstarpos : ∀ ip, 0 < xstar ip)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hακ : α * (μ * (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) / Lτ ^ 2) ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ μ * (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) / Lτ ^ 2 * μ ^ 2)
    (lam : ℕ → Unit → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤
      (1 - α * (μ * (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) / Lτ ^ 2)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 := by
  have hS0 : 0 ≤ (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) :=
    Finset.sum_nonneg fun ip _ => sq_nonneg _
  have e : Real.sqrt (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) ^ 2 = (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) := Real.sq_sqrt hS0
  have hid := section_7_single_pollutant_identifiability N g
  have h := section_7_interior_trial_and_error_linear_rate N τ μ hμ hsm Lτ hLτ0 hLτ g
    (Real.sqrt (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2)) (Real.sqrt_nonneg _) hid B xs hxs hxspos ls hls xstar hxstar hxstarpos
    hB hcs α hα (by rw [e]; exact hακ) (by rw [e]; exact hαC) lam h0 hstep
  intro n
  have := h n
  rwa [e] at this
