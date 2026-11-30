-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_convex_excess_risk_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:43:51.873465+00:00
-- url     : https://prove2.me/submissions/90597a2e-af4c-41d2-a875-93bade6527be

import Mathlib
import Theorems.hex_1d.hex_23.Thm_FoundationsML_MultiClass_one_vs_all_two_class_reduction
import Theorems.hex_46.hex_a4.Thm_FoundationsML_MultiClass_weighted_jensen_surrogate_regret_transfer

open MeasureTheory Finset FoundationsML.MultiClass

theorem solution {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ)
    (hbdd : BddBelow (Set.range φ)) (hd0 : deriv φ 0 < 0)
    (V : ℝ → ℝ) (hV : ∀ q, V q = ⨅ s : ℝ, (q * φ s + (1 - q) * φ (-s)))
    (cφ : ℝ) (hcφ : 0 < cφ)
    (hc : ∀ q q' : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ q' → q' ≤ 1 →
      (q - q') ^ 2 ≤ cφ ^ 2 * (2 * V ((q + q') / 2) - V q - V q'))
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x)) :
    let ΔW : X → ℝ := fun x =>
      ∑ c, ((η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - V (η x c))
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    ConcaveOn ℝ (Set.Icc 0 1) V ∧
    (∀ x, 0 ≤ e x ∧ e x ^ 2 ≤ cφ ^ 2 * ΔW x) ∧
    (Integrable ΔW μ → ∫ x, e x ∂μ ≤ cφ * Real.sqrt (∫ x, ΔW x ∂μ)) := by
  intro ΔW e
  have hne : (univ : Finset (Fin K)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩
  obtain ⟨B, hB⟩ := hbdd
  have hB' : ∀ s, B ≤ φ s := fun s => hB ⟨s, rfl⟩
  -- the infimum is bounded below on [0,1]
  have hbddV : ∀ q, 0 ≤ q → q ≤ 1 →
      BddBelow (Set.range fun s : ℝ => q * φ s + (1 - q) * φ (-s)) := by
    intro q h0 h1
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    have := hB' s; have := hB' (-s)
    nlinarith
  have hVle : ∀ q s, 0 ≤ q → q ≤ 1 → V q ≤ q * φ s + (1 - q) * φ (-s) := by
    intro q s h0 h1
    rw [hV]; exact ciInf_le (hbddV q h0 h1) s
  -- concavity
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) V := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro a ha b hb θ ρ hθ hρ hθρ
    have hab0 : 0 ≤ θ • a + ρ • b := by
      simp only [smul_eq_mul]; nlinarith [ha.1, hb.1]
    rw [hV (θ • a + ρ • b)]
    refine le_ciInf fun s => ?_
    have h1 := hVle a s ha.1 ha.2
    have h2 := hVle b s hb.1 hb.2
    simp only [smul_eq_mul]
    have e1 : (θ * a + ρ * b) * φ s + (1 - (θ * a + ρ * b)) * φ (-s) =
        θ * (a * φ s + (1 - a) * φ (-s)) + ρ * (b * φ s + (1 - b) * φ (-s)) := by
      linear_combination (-φ (-s)) * hθρ
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hθ, mul_le_mul_of_nonneg_left h2 hρ]
  -- each summand of ΔW is nonnegative
  have hη1' : ∀ x c, η x c ≤ 1 := by
    intro x c
    rw [← hη1 x]; exact Finset.single_le_sum (fun k _ => hη0 x k) (mem_univ c)
  have hterm : ∀ x c, 0 ≤ (η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - V (η x c) :=
    fun x c => sub_nonneg.2 (hVle _ _ (hη0 x c) (hη1' x c))
  have hΔ0 : ∀ x, 0 ≤ ΔW x := fun x => sum_nonneg fun c _ => hterm x c
  -- pointwise bound
  have hpt : ∀ x, 0 ≤ e x ∧ e x ^ 2 ≤ cφ ^ 2 * ΔW x := by
    intro x
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image univ (η x) hne
    have hM : univ.sup' hne (η x) = η x j :=
      le_antisymm (Finset.sup'_le _ _ fun c _ => hj c (mem_univ c))
        (Finset.le_sup' (η x) (mem_univ j))
    have he : e x = η x j - η x (T x) := by
      show univ.sup' hne (η x) - η x (T x) = _
      rw [hM]
    have he0 : 0 ≤ e x := by rw [he]; linarith [hj (T x) (mem_univ _)]
    refine ⟨he0, ?_⟩
    rcases (hj (T x) (mem_univ _)).eq_or_lt with heq | hlt
    · rw [he, heq, sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; exact mul_nonneg (sq_nonneg _) (hΔ0 x)
    · set i := T x with hi
      have hij : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      obtain ⟨t, -, -, ht⟩ := one_vs_all_two_class_reduction φ hconv hdiff hd0
        (η x i) (η x j) (f x i) (f x j) (hη0 x i) hlt (hη1' x j) (hT x j)
      have hVm := hVle ((η x i + η x j) / 2) t (by linarith [hη0 x i, hη0 x j])
        (by linarith [hη1' x i, hη1' x j])
      have hcij := hc (η x i) (η x j) (hη0 x i) (hη1' x i) (hη0 x j) (hη1' x j)
      -- ΔW ≥ term i + term j
      have hsub : (∑ c ∈ ({i, j} : Finset (Fin K)),
          ((η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - V (η x c))) ≤ ΔW x :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hterm x c
      rw [Finset.sum_pair hij] at hsub
      have hkey : 2 * V ((η x i + η x j) / 2) - V (η x i) - V (η x j) ≤ ΔW x := by
        nlinarith
      rw [he]
      have : (η x j - η x i) ^ 2 = (η x i - η x j) ^ 2 := by ring
      rw [this]
      exact hcij.trans (mul_le_mul_of_nonneg_left hkey (sq_nonneg _))
  refine ⟨hconc, hpt, fun hΔi => ?_⟩
  -- measurability of e
  have hMm : Measurable fun x => univ.sup' hne (η x) := by
    have : (fun x => univ.sup' hne (η x)) = univ.sup' hne (fun c x => η x c) := by
      funext x; rw [Finset.sup'_apply]
    rw [this]; exact Finset.measurable_sup' hne fun c _ => hηm c
  have hTe : Measurable fun x => η x (T x) := by
    have : (fun x => η x (T x)) = fun x => ∑ c, (if T x = c then η x c else 0) := by
      funext x; rw [Finset.sum_ite_eq]; simp
    rw [this]
    refine Finset.measurable_sum _ fun c _ => ?_
    exact Measurable.ite (hTm (measurableSet_singleton c)) (hηm c) measurable_const
  have hem : Measurable e := hMm.sub hTe
  have hei : Integrable e μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hem.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt x).1]
    have h1 : univ.sup' hne (η x) ≤ 1 := Finset.sup'_le _ _ fun c _ => hη1' x c
    have := hη0 x (T x)
    show univ.sup' hne (η x) - η x (T x) ≤ 1
    linarith
  -- Jensen with v ≡ 1 and ζ(ε) = ε² / cφ²
  set ζ : ℝ → ℝ := fun ε => ε ^ 2 / cφ ^ 2 with hζ
  have hcφ2 : 0 < cφ ^ 2 := by positivity
  have hconvζ : ConvexOn ℝ (Set.Ici 0) ζ := by
    have := (convexOn_pow 2).smul (inv_nonneg.2 hcφ2.le)
    refine this.congr fun ε _ => ?_
    simp [hζ, smul_eq_mul, div_eq_inv_mul]
  have hptw : ∀ x, (fun _ => (1 : ℝ)) x * ζ (e x / (fun _ => (1 : ℝ)) x) ≤ ΔW x := by
    intro x
    simp only [one_mul, div_one, hζ]
    rw [div_le_iff₀ hcφ2, mul_comm]; exact (hpt x).2
  have hζi : Integrable (fun x => (fun _ => (1 : ℝ)) x * ζ (e x / (fun _ => (1 : ℝ)) x)) μ := by
    refine Integrable.mono' hΔi ?_ (ae_of_all _ fun x => ?_)
    · simp only [one_mul, div_one, hζ]
      exact ((hem.pow_const 2).div_const _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [one_mul, div_one, hζ]; positivity)]
      exact hptw x
  have hJ := weighted_jensen_surrogate_regret_transfer μ e (fun _ => 1) ΔW ζ
    (fun x => (hpt x).1) (fun _ => one_pos) (by simp) hei (integrable_const _) hΔi hζi hconvζ hptw
  have hE0 : 0 ≤ ∫ x, e x ∂μ := integral_nonneg fun x => (hpt x).1
  have hD0 : 0 ≤ ∫ x, ΔW x ∂μ := integral_nonneg hΔ0
  simp only [hζ] at hJ
  rw [div_le_iff₀ hcφ2] at hJ
  rw [← Real.sqrt_sq hE0, ← Real.sqrt_sq hcφ.le, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)
