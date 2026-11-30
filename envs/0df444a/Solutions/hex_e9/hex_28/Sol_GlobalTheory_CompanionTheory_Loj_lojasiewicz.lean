-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Loj.lojasiewicz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:35.614832+00:00
-- url     : https://prove2.me/submissions/a05f2187-5e59-4619-9f57-e66794639822

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
import Theorems.hex_66.hex_dc.Thm_GlobalTheory_CompanionTheory_Loj_one_variable
import Theorems.hex_90.hex_51.Thm_GlobalTheory_CompanionTheory_Loj_analyticAt_iterate_dirDeriv
import Theorems.hex_a7.hex_ac.Thm_GlobalTheory_CompanionTheory_Loj_analyticAt_line
import Theorems.hex_92.hex_e7.Thm_GlobalTheory_CompanionTheory_Loj_iteratedDeriv_line
import Theorems.hex_d6.hex_ad.Thm_GlobalTheory_CompanionTheory_Loj_order_le_of_iteratedDeriv_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.CompanionTheory.Loj
theorem _root_.solution (e : ℕ) (f g : (Fin e → ℂ) → ℂ) (x : Fin e → ℂ) (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (hfg : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ^ N ≤ C * ‖g y‖ := by
  by_cases hz : ∀ᶠ y in 𝓝 x, g y = 0
  · refine ⟨1, 0, one_pos, ?_⟩
    filter_upwards [hz, hfg] with y h1 h2
    simp [h2 h1]
  obtain ⟨r₀, hr₀, han⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨y₁, hy₁, hgy₁⟩ : ∃ y₁ ∈ ball x r₀, g y₁ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hz (by filter_upwards [ball_mem_nhds x hr₀] with y hy using hcon y hy)
  set v := y₁ - x with hv
  have hvr : ‖v‖ < r₀ := by simpa [hv, dist_eq_norm] using hy₁
  set φ : ℂ → ℂ := fun ζ => g (x + ζ • v) with hφ
  have hgU : ∀ y ∈ ball x r₀, AnalyticAt ℂ g y := fun y hy => (han y hy).2
  have hφa : ∀ ζ : ℂ, x + ζ • v ∈ ball x r₀ → AnalyticAt ℂ φ ζ := fun ζ hζ =>
    AnalyticAt.comp (g := g) (f := fun ζ : ℂ => x + ζ • v) (hgU _ hζ) (analyticAt_line x v ζ)
  have hunit : ∀ ζ ∈ closedBall (0 : ℂ) 1, x + ζ • v ∈ ball x r₀ := by
    intro ζ hζ
    have h1 : ‖ζ‖ ≤ 1 := by simpa using hζ
    have h2 : ‖ζ • v‖ ≤ ‖v‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    simpa [dist_eq_norm] using lt_of_le_of_lt h2 hvr
  have hφ0 : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), φ ζ ≠ 0 := by
    refine ((hφa 0 (hunit 0 (by simp))).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
    intro hev
    have hA : AnalyticOnNhd ℂ φ (closedBall (0 : ℂ) 1) := fun ζ hζ => hφa ζ (hunit ζ hζ)
    have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall (0 : ℂ) 1).isPreconnected (z₀ := 0) (by simp) hev
      (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp)
    apply hgy₁
    simpa [hφ, hv] using this
  obtain ⟨i, hi⟩ : ∃ i, iteratedDeriv i φ 0 ≠ 0 := by
    have hφ00 := hφa 0 (hunit 0 (by simp))
    have hne : analyticOrderAt φ 0 ≠ ⊤ := by
      intro htop
      have h' := (analyticOrderAt_eq_top.1 htop).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
      obtain ⟨z, hz1, hz2⟩ := (hφ0.and h').exists
      exact hz1 hz2
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hne
    by_contra hcon
    push_neg at hcon
    have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := d + 1) hφ00).2
      (fun j _ => hcon j)
    rw [← hd] at this
    have h2 : d + 1 ≤ d := by exact_mod_cast this
    omega
  set G := (dirDeriv v)^[i] g with hG
  have hGx : G x ≠ 0 := by
    have := iteratedDeriv_line isOpen_ball hgU x v i 0 (hunit 0 (by simp))
    rw [show (fun ζ : ℂ => g (x + ζ • v)) = φ from rfl] at this
    simpa [this] using hi
  have hGc : ContinuousAt G x :=
    (analyticAt_iterate_dirDeriv v hg i).continuousAt
  set M := ‖f x‖ + 1 with hM
  have hfb : ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M :=
    (hf.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun y hy => le_of_lt hy
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff_ball.1
    (((hfg.and (hGc.eventually_ne hGx)).and hfb).and (ball_mem_nhds x hr₀))
  obtain ⟨ε, hε, hφε⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hφ0)
  set ρ := min (ε / 2) (r / (2 * (‖v‖ + 1))) with hρdef
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρε : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρv : ρ * ‖v‖ < r / 2 := by
    have h1 : ρ * (‖v‖ + 1) ≤ r / 2 := by
      have h2 : ρ ≤ r / (2 * (‖v‖ + 1)) := min_le_right _ _
      calc ρ * (‖v‖ + 1) ≤ r / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
            mul_le_mul_of_nonneg_right h2 hv1.le
        _ = r / 2 := by field_simp
    nlinarith
  have hclose : ∀ y ∈ ball x (r / 2), ∀ ζ ∈ closedBall (0 : ℂ) ρ, y + ζ • v ∈ ball x r := by
    intro y hy ζ hζ
    have h1 : ‖ζ‖ ≤ ρ := by simpa using hζ
    have h2 : ‖ζ • v‖ ≤ ρ * ‖v‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : ‖y - x‖ < r / 2 := by simpa [dist_eq_norm] using hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y + ζ • v - x‖ = ‖(y - x) + ζ • v‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖ζ • v‖ := norm_add_le _ _
      _ < r := by linarith
  have hxr : x ∈ ball x (r / 2) := mem_ball_self (by positivity)
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ ∈ closedBall (0 : ℂ) ρ := fun ζ hζ => sphere_subset_closedBall hζ
  have hcont : ContinuousOn (fun ζ => ‖φ ζ‖) (sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have h1 := (hP _ (hclose x hxr ζ (hsph ζ hζ))).2
    exact (hφa ζ h1).continuousAt.norm.continuousWithinAt
  have hne : (sphere (0 : ℂ) ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
  obtain ⟨ζ₀, hζ₀, hmin⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMinOn hne hcont
  have hφpos : ∀ ζ ∈ sphere (0 : ℂ) ρ, φ ζ ≠ 0 := by
    intro ζ hζ
    have h1 : ‖ζ‖ = ρ := by simpa using hζ
    refine hφε ζ (by simp [h1, hρε]) ?_
    intro h0
    have h00 : ζ = 0 := by simpa using h0
    rw [h00, norm_zero] at h1
    exact hρ.ne h1
  set m := ‖φ ζ₀‖ / 2 with hmdef
  have hm : 0 < m := by
    have := norm_pos_iff.2 (hφpos ζ₀ hζ₀)
    positivity
  have htube : ∀ᶠ y in 𝓝 x, ∀ ζ ∈ sphere (0 : ℂ) ρ, m < ‖g (y + ζ • v)‖ := by
    refine (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually fun ζ hζ => ?_
    have h1 : x + ζ • v ∈ ball x r₀ := (hP _ (hclose x hxr ζ (hsph ζ hζ))).2
    have hc : ContinuousAt (fun p : (Fin e → ℂ) × ℂ => ‖g (p.1 + p.2 • v)‖) (x, ζ) := by
      have h2 : ContinuousAt (fun p : (Fin e → ℂ) × ℂ => p.1 + p.2 • v) (x, ζ) := by fun_prop
      exact (ContinuousAt.comp (g := g) (f := fun p : (Fin e → ℂ) × ℂ => p.1 + p.2 • v)
        (x := (x, ζ)) (hgU _ h1).continuousAt h2).norm
    have hlt : m < ‖g (x + ζ • v)‖ := by
      have h3 : ‖φ ζ₀‖ ≤ ‖φ ζ‖ := hmin hζ
      have h4 : 0 < ‖φ ζ₀‖ := norm_pos_iff.2 (hφpos ζ₀ hζ₀)
      have h5 : ‖φ ζ‖ = ‖g (x + ζ • v)‖ := rfl
      rw [hmdef]
      linarith
    exact hc.eventually (lt_mem_nhds hlt)
  refine ⟨i + 1, M ^ (i + 1) / m, Nat.succ_pos i, ?_⟩
  filter_upwards [htube, ball_mem_nhds x (half_pos hr)] with y ht hy
  have hin := hclose y hy
  have key := one_variable (f := fun ζ : ℂ => f (y + ζ • v)) (g := fun ζ : ℂ => g (y + ζ • v))
    (ρ := ρ) (m := m) (M := M) (d := i) hρ hm
    (fun z hzm => AnalyticAt.comp (g := f) (f := fun ζ : ℂ => y + ζ • v)
      (han _ (hP _ (hin z hzm)).2).1 (analyticAt_line y v z))
    (fun z hzm => AnalyticAt.comp (g := g) (f := fun ζ : ℂ => y + ζ • v)
      (han _ (hP _ (hin z hzm)).2).2 (analyticAt_line y v z))
    (fun z hzm => (ht z hzm).le)
    (fun z hzm => (hP _ (hin z (hsph z hzm))).1.2)
    (fun z hzm h0 => by
      have hQ := hP _ (hin z hzm)
      refine ⟨hQ.1.1.1 h0, order_le_of_iteratedDeriv_ne
        (AnalyticAt.comp (g := g) (f := fun ζ : ℂ => y + ζ • v)
          (han _ hQ.2).2 (analyticAt_line y v z)) ?_⟩
      show iteratedDeriv i (fun ζ : ℂ => g (y + ζ • v)) z ≠ 0
      rw [iteratedDeriv_line isOpen_ball hgU y v i z hQ.2]
      exact hQ.1.1.2)
  simpa using key
end GlobalTheory.CompanionTheory.Loj
