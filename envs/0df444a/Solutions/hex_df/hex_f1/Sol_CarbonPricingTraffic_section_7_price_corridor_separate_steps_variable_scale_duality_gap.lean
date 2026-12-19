-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_variable_scale_duality_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:21:39.829366+00:00
-- url     : https://prove2.me/submissions/69555be9-7b6e-40a7-9859-a31d4a1b3c6a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function
import Theorems.hex_11.hex_39.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_variable_scale_dual_gap_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, 2 * α k * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    ψ ls = Φ xstar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xstar - B j) ∧
    (∀ s : J → ℝ, (∀ j, lo j ≤ s j ∧ s j ≤ hi j) → ψ s ≤ ψ ls) ∧
    ∀ n : ℕ, 0 ≤ ψ ls - ψ (lam n) ∧
      (∑ k ∈ Finset.range n, α k) * (ψ ls - ψ (lam n)) ≤ (∑ j, (lam 0 j - ls j) ^ 2 / w j) / 2 := by
  intro ψ
  have hls : ∀ j, 0 ≤ ls j := fun j => (hlo j).trans (hlsb j).1
  obtain ⟨-, hsup, -⟩ := lemma_4_1_multi_value_function N τ Φ hΦ g
  have hv := hsup ls hls xstar hxstar
  -- the value of the dual function at the corridor equilibrium price
  have hval : ψ ls = Φ xstar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xstar - B j) := by
    have e : ψ ls = Φ xstar + ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar -
        ∑ j, ls j * B j := by
      rw [← hv.1]
    have e2 : ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar - ∑ j, ls j * B j =
        ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xstar - B j) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- the corridor equilibrium price maximizes the dual function over the corridor
  have hmax : ∀ s : J → ℝ, (∀ j, lo j ≤ s j ∧ s j ≤ hi j) → ψ s ≤ ψ ls := by
    intro s hs
    have h := hv.2 s
    have es : ψ s = sInf ((fun y => Φ y + ∑ j, s j * Inst.totalExt (Inst.constExt g) j y) ''
        N.feasible) - ∑ j, s j * B j := rfl
    have el : ψ ls = sInf ((fun y => Φ y + ∑ j, ls j * Inst.totalExt (Inst.constExt g) j y) ''
        N.feasible) - ∑ j, ls j * B j := rfl
    have e2 : ∑ j, (s j - ls j) * Inst.totalExt (Inst.constExt g) j xstar - ∑ j, s j * B j +
        ∑ j, ls j * B j =
        ∑ j, (s j - ls j) * (Inst.totalExt (Inst.constExt g) j xstar - B j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e3 : ∑ j, (s j - ls j) * (Inst.totalExt (Inst.constExt g) j xstar - B j) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      rcases lt_trichotomy (s j) (ls j) with hlt | heq | hgt
      · have := hup j (lt_of_le_of_lt (hs j).1 hlt)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · rw [heq, sub_self, zero_mul]
      · have := hdown j (lt_of_lt_of_le hgt (hs j).2)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hlh : ∀ j, lo j ≤ hi j := fun j => (h0 j).1.trans (h0 j).2
  have hbox : ∀ k j, lo j ≤ lam k j ∧ lam k j ≤ hi j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact ⟨le_min (hlh j) (le_max_left _ _), min_le_left _ _⟩
  obtain ⟨-, hrate⟩ := section_7_price_corridor_separate_steps_variable_scale_dual_gap_rate N τ μ hμ hsm Φ hΦ g B w hw
    xs hxs α hα hαC lo hi hlo lam h0 hstep
  refine ⟨hval, hmax, fun n => ⟨?_, ?_⟩⟩
  · have := hmax (lam n) (hbox n)
    linarith
  · exact hrate ls hlsb n
