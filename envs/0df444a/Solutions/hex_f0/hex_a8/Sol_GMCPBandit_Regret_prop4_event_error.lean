-- Prove2me | solution 1 for GMCPBandit.Regret.prop4_event_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:45:33.276525+00:00
-- url     : https://prove2.me/submissions/e05c48fb-00d4-485d-9c3c-576ad9368108

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_d9.hex_a5.Thm_GMCPBandit_Regret_two_step_wl_error
import Theorems.hex_8f.hex_92.Thm_GMCPBandit_Regret_glm_loss_subgradient
import Theorems.hex_7a.hex_13.Thm_GMCPBandit_Regret_glm_loss_taylor_lower
import Theorems.hex_0a.hex_33.Thm_GMCPBandit_Regret_sample_curvature_from_net

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma core_d2_nonneg (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (η : ℝ) :
    0 ≤ iteratedDeriv 2 (fun η => negLogDens g r η) η := by
  have hcd := (hA5.2.2.2 r hr).1
  have hcv := (hA5.2.2.2 r hr).2.1
  have hmono := hcv.monotoneOn_deriv (fun x _ => (hcd.differentiable (by simp)) x)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (monotoneOn_univ.mp hmono).deriv_nonneg

private lemma core_d2_lip (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (t₁ t₂ : ℝ) (h₁ : |t₁| ≤ xmax * b)
    (h₂ : |t₂| ≤ xmax * b) :
    |iteratedDeriv 2 (fun η => negLogDens g r η) t₁ -
      iteratedDeriv 2 (fun η => negLogDens g r η) t₂| ≤ σ3 * |t₁ - t₂| := by
  have hcd := (hA5.2.2.2 r hr).1
  have hdiff : Differentiable ℝ (iteratedDeriv 2 (fun η => negLogDens g r η)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (ContDiff.iterate_deriv 2 hcd).differentiable (by simp)
  have hmem : ∀ t, |t| ≤ xmax * b → t ∈ Set.Icc (-(b * xmax)) (b * xmax) := fun t ht => by
    rw [mul_comm] at ht; exact abs_le.mp ht
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (-(b * xmax)) (b * xmax))
    (f := iteratedDeriv 2 (fun η => negLogDens g r η)) (C := σ3) (fun x _ => hdiff x)
    (fun x hx => by
      rw [← iteratedDeriv_succ]
      exact ((hA5.2.2.2 r hr).2.2 x (abs_le.mpr hx)).2.2)
    (convex_Icc _ _) (hmem t₂ h₂) (hmem t₁ h₁)
  simpa [Real.norm_eq_abs] using this

private lemma core_l1_seg {d : ℕ} (v w : Fin d → ℝ) (b τ : ℝ) (hv : l1 v ≤ b) (hw : l1 w ≤ b)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : l1 (v + τ • (w - v)) ≤ b := by
  have h : ∀ i, |(v + τ • (w - v)) i| ≤ (1 - τ) * |v i| + τ * |w i| := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have : v i + τ * (w i - v i) = (1 - τ) * v i + τ * w i := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ),
      abs_of_nonneg hτ.1]
  calc l1 (v + τ • (w - v)) ≤ ∑ i, ((1 - τ) * |v i| + τ * |w i|) := Finset.sum_le_sum fun i _ => h i
    _ = (1 - τ) * l1 v + τ * l1 w := by
        unfold l1; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 - τ) * b + τ * b := by
        have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
        nlinarith [hτ.1]
    _ = b := by ring

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d K : ℕ} (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ))
    [IsFiniteMeasure PX] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h pstar κ σ σ2 σ3 : ℝ) (Ko Ks : Finset (Fin K))
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar)
    (hA4 : A4 𝒳 PX ν g β Ko h s b κ) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (k : Fin K) (hk : k ∈ Ko)
    (n : ℕ) (hn : 1 ≤ n) (D : Fin n → (Fin d → ℝ) × ℝ) (hD𝒳 : ∀ j, (D j).1 ∈ 𝒳)
    (hDr : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax) (lam a : ℝ) (hlam : 0 < lam)
    (hca : 15 ≤ pstar * κ / (4 * s) * a) (N : Finset (Fin d → ℝ)) (hN : ∀ ξ' ∈ N, l1 ξ' ≤ b)
    (hnet : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b →
      ∃ ξ' ∈ N, l1 (ξ - ξ') ≤ pstar * κ / (64 * s * σ3 * xmax ^ 3))
    (hgrad : ∀ i, |(∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ β k) * (D j).1 i) /
      n| ≤ lam / 4)
    (hdev : ∀ ξ' ∈ N, ∀ i l, |(∑ j, (optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (D j).1 *
        iteratedDeriv 2 (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ ξ') * (D j).1 i * (D j).1 l) /
          n - (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ' i l| ≤
        pstar * κ / (64 * s)) :
    l1 (twoStepEst sel lam a n D - β k) ≤ 20 * s * lam / (pstar * κ) := by
  classical
  obtain ⟨hxmax, hs, -, -, hb, hdom, -, -, hl1⟩ := hA1
  obtain ⟨-, hpstar, -, -, -, hU⟩ := hA3
  obtain ⟨hκ, hRE4⟩ := hA4
  have hσ3 : 0 < σ3 := hA5.2.2.1
  set U := optRegion 𝒳 ν g β h k with hUdef
  set S := supp (β k) with hS
  set c : ℝ := pstar * κ / (4 * s) with hc
  have hc0 : 0 < c := by positivity
  have hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η) :=
    fun r hr => ⟨(hA5.2.2.2 r hr).1, (hA5.2.2.2 r hr).2.1⟩
  have hsupp : ∀ j, j ∉ S → β k j = 0 := by
    intro j hj
    simp only [hS, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj
  have hnpos : 0 < n := hn
  -- the matrices of the net
  set M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun ξ' =>
    Matrix.of (fun i l => (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ' i l) with hM
  have hPXU : pstar ≤ (PX U).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top PX U)).mp (hU k hk)
  have hRE : ∀ ξ' ∈ N, ∀ u : Fin d → ℝ, l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      pstar * κ / s * l1 (restrictTo S u) ^ 2 ≤ u ⬝ᵥ (M ξ').mulVec u := by
    intro ξ' hξ' u hu
    have h4 := hRE4 k hk ξ' (hN ξ' hξ') u hu
    have hMeq : M ξ' = (PX U).toReal • condHessian 𝒳 PX ν g β h k ξ' := by
      ext i l; simp [hM]
    rw [hMeq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h0 : 0 ≤ κ / s * l1 (restrictTo S u) ^ 2 := by positivity
    calc pstar * κ / s * l1 (restrictTo S u) ^ 2 = pstar * (κ / s * l1 (restrictTo S u) ^ 2) := by
          ring
      _ ≤ (PX U).toReal * (κ / s * l1 (restrictTo S u) ^ 2) := mul_le_mul_of_nonneg_right hPXU h0
      _ ≤ (PX U).toReal * (u ⬝ᵥ (condHessian 𝒳 PX ν g β h k ξ').mulVec u) :=
          mul_le_mul_of_nonneg_left h4 (by linarith)
  have hcurvnet := sample_curvature_from_net hnpos D U
    (fun r t => iteratedDeriv 2 (fun η => negLogDens g r η) t) S N M xmax b σ3
    (pstar * κ / (64 * s * σ3 * xmax ^ 3)) (pstar * κ / (64 * s)) (pstar * κ / s)
    hxmax.le hσ3.le (by positivity) (by positivity) (fun j i => hdom _ (hD𝒳 j) i)
    (fun j t => core_d2_nonneg g Rmax b xmax σ σ2 σ3 hA5 _ (hDr j) t)
    (fun j t₁ t₂ h₁ h₂ => core_d2_lip g Rmax b xmax σ σ2 σ3 hA5 _ (hDr j) t₁ t₂ h₁ h₂)
    hN hnet (fun ξ' hξ' i l => by simpa [hM] using hdev ξ' hξ' i l) hRE
  have hconst : pstar * κ / s - 16 * (pstar * κ / (64 * s)) -
      16 * σ3 * (pstar * κ / (64 * s * σ3 * xmax ^ 3)) * xmax ^ 3 = 2 * c := by
    rw [hc]; field_simp; ring
  have hcurv : ∀ β' ∈ feasibleBall d b,
      l1 (restrictTo Sᶜ (β' - β k)) ≤ 3 * l1 (restrictTo S (β' - β k)) →
      c * l1 (restrictTo S (β' - β k)) ^ 2 ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β k)) / n -
        (fun i => (∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ β k) * (D j).1 i) / n)
          ⬝ᵥ (β' - β k) := by
    intro β' hβ' hu
    have hQ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 2 * c * l1 (restrictTo S (β' - β k)) ^ 2 ≤
        (∑ j, iteratedDeriv 2 (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ (β k + τ • (β' - β k))) *
          ((D j).1 ⬝ᵥ (β' - β k)) ^ 2) / n := by
      intro τ hτ
      have := hcurvnet (β k + τ • (β' - β k)) (core_l1_seg (β k) β' b τ (hl1 k) hβ' hτ)
        (β' - β k) hu
      rw [hconst] at this
      exact this
    have := glm_loss_taylor_lower g Rmax (fun r hr => (hF r hr).1) D hDr (β k) (β' - β k) _ hQ
    rw [add_sub_cancel] at this
    linarith
  have hmain := two_step_wl_error g Rmax b sel hsel n hn D hDr S (β k)
    (fun i => (∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ β k) * (D j).1 i) / n)
    (hl1 k) hsupp lam a c hlam hc0 hca hgrad
    (fun β' _ => glm_loss_subgradient g Rmax hF D hDr (β k) β') hcurv
  calc l1 (twoStepEst sel lam a n D - β k) ≤ 5 * lam / c := hmain
    _ = 20 * s * lam / (pstar * κ) := by rw [hc]; field_simp; ring

