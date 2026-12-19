-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale_price_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:57:07.087108+00:00
-- url     : https://prove2.me/submissions/75454a9b-38e7-4361-9de7-3de14beb123d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_fb.hex_48.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_variable_step_price_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (hdiv : ¬ Summable α) :
    ∃ lb : J → ℝ, (∀ j, 0 ≤ lb j) ∧ xstar ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lb j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) := by
  set s : J → ℝ := fun j => Real.sqrt (w j) with hs
  have hs0 : ∀ j, 0 < s j := fun j => Real.sqrt_pos.mpr (hw j)
  have hss : ∀ j, s j * s j = w j := fun j => Real.mul_self_sqrt (hw j).le
  -- rescaled data
  set g' : J → N.Path → ℝ := fun j ip => s j * g j ip with hg'
  set B' : J → ℝ := fun j => s j * B j with hB'
  set obs' : ℕ → J → ℝ := fun k j => s j * obs k j with hobs'
  set lam' : ℕ → J → ℝ := fun k j => lam k j / s j with hlam'
  set ls' : J → ℝ := fun j => ls j / s j with hls'
  set xs' : (J → ℝ) → N.Flow := fun l => xs (fun j => s j * l j) with hxs'
  have hcost : ∀ l l' : J → ℝ, (∀ j, l' j * s j = l j) →
      Inst.pricedCost τ (Inst.constExt g') l' = Inst.pricedCost τ (Inst.constExt g) l := by
    intro l l' hl
    funext x ip
    simp only [Inst.pricedCost, Inst.constExt, hg']
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← hl j]; ring
  have hWE : ∀ l l' : J → ℝ, (∀ j, l' j * s j = l j) →
      N.WE τ (Inst.constExt g') l' = N.WE τ (Inst.constExt g) l := by
    intro l l' hl
    simp only [Inst.WE, hcost l l' hl]
  have hG : ∀ j x, Inst.totalExt (Inst.constExt g') j x = s j * Inst.totalExt (Inst.constExt g) j x := by
    intro j x
    simp only [Inst.totalExt, Inst.constExt, hg', Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
  have hdiv_mul : ∀ j (a : ℝ), a / s j * s j = a := fun j a => div_mul_cancel₀ a (hs0 j).ne'
  have hxlam : ∀ k, xs' (lam' k) = xs (lam k) := by
    intro k
    simp only [hxs', hlam']
    congr 1
    funext j
    field_simp [(hs0 j).ne']
  have hnoise : ∀ k, ∑ j, (obs' k j - Inst.totalExt (Inst.constExt g') j (xs' (lam' k))) ^ 2 =
      ∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2 := by
    intro k
    rw [hxlam k]
    exact Finset.sum_congr rfl fun j _ => by rw [hG, hobs', ← hss j]; ring
  have h := section_7_multi_pollutant_trial_and_error_noisy_variable_step_price_convergence N τ μ hμ hsm
    g' B' α hα
    (fun k => by
      have e : ∑ j, ∑ ip, g' j ip ^ 2 = ∑ j, w j * ∑ ip, g j ip ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ip _ => by rw [hg', ← hss j]; ring
      rw [e]; exact hαC k)
    xs'
    (fun l hl => by
      rw [hWE (fun j => s j * l j) l (fun j => by ring)]
      exact hxs _ fun j => mul_nonneg (hs0 j).le (hl j))
    ls' (fun j => div_nonneg (hls j) (hs0 j).le) xstar
    (by rw [hWE ls ls' (fun j => hdiv_mul j (ls j))]; exact hxstar)
    (fun j => by rw [hG]; exact mul_le_mul_of_nonneg_left (hB j) (hs0 j).le)
    (fun j => by
      rw [hG]
      have e : ls' j * (B' j - s j * Inst.totalExt (Inst.constExt g) j xstar) =
          ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) := by
        simp only [hls', hB']; field_simp [(hs0 j).ne']
      rw [e]; exact hcs j)
    lam' (fun j => div_nonneg (h0 j) (hs0 j).le) obs'
    (fun k j => by
      simp only [hlam', hobs', hB']
      rw [hstep k j, ← max_div_div_right (hs0 j).le, zero_div]
      congr 1
      rw [← hss j]; field_simp [(hs0 j).ne'])
    V (fun k => by rw [hnoise k]; exact hV k)
    S (fun n => by simp only [hnoise]; exact hS n) hdiv
  obtain ⟨lb', hlb0, hlbWE, hlbcs, hlim⟩ := h
  refine ⟨fun j => s j * lb' j, fun j => mul_nonneg (hs0 j).le (hlb0 j), ?_, ?_, ?_⟩
  · rw [← hWE (fun j => s j * lb' j) lb' (fun j => by ring)]; exact hlbWE
  · intro j
    have e := hlbcs j
    rw [hG] at e
    simp only [hB'] at e
    calc s j * lb' j * (B j - Inst.totalExt (Inst.constExt g) j xstar) =
        lb' j * (s j * B j - s j * Inst.totalExt (Inst.constExt g) j xstar) := by ring
      _ = 0 := e
  · rw [tendsto_pi_nhds]
    intro j
    have hj := (tendsto_pi_nhds.1 hlim j).const_mul (s j)
    refine hj.congr fun k => ?_
    simp only [hlam']
    field_simp [(hs0 j).ne']
