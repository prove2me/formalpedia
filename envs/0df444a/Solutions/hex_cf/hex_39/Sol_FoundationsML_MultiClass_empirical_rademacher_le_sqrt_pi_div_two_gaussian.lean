-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_rademacher_le_sqrt_pi_div_two_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:03:42.765627+00:00
-- url     : https://prove2.me/submissions/5caeef74-2d7e-4692-b28b-13238cadde0a

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open MeasureTheory ProbabilityTheory Real FoundationsML.MultiClass

namespace KPGMAux

lemma gauss_abs_mean : ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / π) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hf : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun y : ℝ => (Real.sqrt (2 * π))⁻¹ * (y * Real.exp (-(1 / 2) * y ^ 2))) |x| := by
    funext x
    simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    ring_nf
  rw [hf, integral_comp_abs (f := fun y : ℝ => (Real.sqrt (2 * π))⁻¹ * (y * Real.exp (-(1 / 2) * y ^ 2))),
    integral_const_mul]
  have hI : ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-(1 / 2) * y ^ 2) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    have e : ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-(1 / 2) * y ^ 2) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ (1 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      simp only [Real.rpow_one]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, h]
    norm_num
  rw [hI, mul_one]
  have hpi : 0 < π := Real.pi_pos
  rw [show (2 : ℝ) / π = 4 / (2 * π) by field_simp; ring, Real.sqrt_div' _ (by positivity),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

noncomputable abbrev γm (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1

noncomputable def sg {m : ℕ} (σ : Fin m → Bool) (i : Fin m) : ℝ := if σ i then 1 else -1

lemma sg_abs {m : ℕ} (σ : Fin m → Bool) (i : Fin m) : |sg σ i| = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma coord_int (m : ℕ) (i : Fin m) : Integrable (fun v : Fin m → ℝ => |v i|) (γm m) := by
  have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  exact (measurePreserving_eval (μ := fun _ : Fin m => gaussianReal 0 1) i).integrable_comp_of_integrable h1

lemma coord_integral (m : ℕ) (i : Fin m) :
    ∫ v : Fin m → ℝ, |v i| ∂(γm m) = Real.sqrt (2 / π) := by
  rw [← gauss_abs_mean, ← (measurePreserving_eval (μ := fun _ : Fin m => gaussianReal 0 1) i).map_eq,
    integral_map (measurePreserving_eval (μ := fun _ : Fin m => gaussianReal 0 1) i).measurable.aemeasurable
      continuous_abs.aestronglyMeasurable]

/-- sign flips preserve the standard Gaussian product measure -/
lemma flip_map (m : ℕ) (σ : Fin m → Bool) :
    (γm m).map (fun v i => sg σ i * v i) = γm m := by
  have hmap : ∀ i, (gaussianReal 0 1).map (fun x : ℝ => sg σ i * x) = gaussianReal 0 1 := by
    intro i
    unfold sg
    split_ifs
    · simp
    · have := gaussianReal_map_neg (μ := 0) (v := 1)
      simp only [neg_zero] at this
      convert this using 2
      funext x; ring
  unfold γm
  rw [Measure.pi_map_pi (f := fun i (x : ℝ) => sg σ i * x)
    (fun i => (measurable_id.const_mul (sg σ i)).aemeasurable)]
  congr 1
  funext i
  exact hmap i

end KPGMAux

open KPGMAux

theorem solution {Z : Type*} (m : ℕ) (hm : 0 < m) (S : Fin m → Z) (G : Finset (Z → ℝ))
    (hG : G.Nonempty) :
    EmpiricalRademacherComplexity (↑G : Set (Z → ℝ)) S ≤
      Real.sqrt (π / 2) * ∫ g : Fin m → ℝ,
        G.sup' hG (fun f => (1 / (m : ℝ)) * ∑ i, g i * f (S i))
          ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  classical
  set Φ : (Fin m → ℝ) → ℝ := fun v => G.sup' hG (fun f => (1 / (m : ℝ)) * ∑ i, v i * f (S i))
    with hΦ
  set c : ℝ := Real.sqrt (2 / π) with hc
  have hpi : 0 < π := Real.pi_pos
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  -- continuity and a linear bound for Φ
  have hΦc : Continuous Φ := by
    apply Continuous.finset_sup'_apply hG
    intro f _
    fun_prop
  set C0 : ℝ := ∑ f ∈ G, ∑ i, |f (S i)| with hC0
  have hfC : ∀ f ∈ G, ∀ i, |f (S i)| ≤ C0 := by
    intro f hf i
    calc |f (S i)| ≤ ∑ i', |f (S i')| :=
          Finset.single_le_sum (f := fun i' => |f (S i')|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ C0 := Finset.single_le_sum (f := fun f => ∑ i', |f (S i')|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hf
  have hΦb : ∀ w : Fin m → ℝ, |Φ w| ≤ C0 / m * ∑ i, |w i| := by
    intro w
    obtain ⟨f, hf, hfeq⟩ := Finset.exists_mem_eq_sup' hG (fun f => (1 / (m : ℝ)) * ∑ i, w i * f (S i))
    simp only [hΦ]
    rw [hfeq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
    calc 1 / (m : ℝ) * |∑ i, w i * f (S i)| ≤ 1 / m * ∑ i, |w i| * C0 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfC f hf i) (abs_nonneg _)
      _ = C0 / m * ∑ i, |w i| := by rw [← Finset.sum_mul]; ring
  have hsumabs : Integrable (fun v : Fin m → ℝ => C0 / m * ∑ i, |v i|) (γm m) :=
    (integrable_finsetSum _ fun i _ => coord_int m i).const_mul _
  have hint : ∀ T : (Fin m → ℝ) → (Fin m → ℝ), Continuous T → (∀ v i, |T v i| = |v i|) →
      Integrable (fun v => Φ (T v)) (γm m) := by
    intro T hT hTabs
    refine Integrable.mono' hsumabs (hΦc.comp hT).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro v
    rw [Real.norm_eq_abs]
    have := hΦb (T v)
    simp only [hTabs] at this
    exact this
  -- Step 1: for each σ, c • (inner sup) ≤ ∫ Φ(σ ⊙ |v|)
  have hstep : ∀ σ : Fin m → Bool,
      c * sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) ''
        (↑G : Set (Z → ℝ))) ≤ ∫ v, Φ (fun i => sg σ i * |v i|) ∂(γm m) := by
    intro σ
    rw [← le_div_iff₀' hc0]
    apply csSup_le
    · obtain ⟨f, hf⟩ := hG; exact ⟨_, ⟨f, hf, rfl⟩⟩
    · rintro _ ⟨f, hf, rfl⟩
      rw [le_div_iff₀' hc0]
      have hlin : ∫ v, (1 / (m : ℝ)) * ∑ i, (sg σ i * |v i|) * f (S i) ∂(γm m) =
          c * ((1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * f (S i)) := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
          ((coord_int m i).const_mul (sg σ i)).mul_const (f (S i)))]
        simp_rw [integral_mul_const, integral_const_mul, coord_integral]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sg]; ring
      rw [← hlin]
      apply integral_mono
      · exact (integrable_finsetSum _ fun i _ =>
          ((coord_int m i).const_mul (sg σ i)).mul_const (f (S i))).const_mul _
      · exact hint (fun v i => sg σ i * |v i|) (by fun_prop) (fun v i => by rw [abs_mul, sg_abs, one_mul, abs_abs])
      · intro v
        exact Finset.le_sup' (fun f => (1 / (m : ℝ)) * ∑ i, (sg σ i * |v i|) * f (S i)) hf
  -- Step 2: pointwise symmetrization of sign patterns
  have hsym : ∀ v : Fin m → ℝ, ∑ σ : Fin m → Bool, Φ (fun i => sg σ i * |v i|) =
      ∑ σ : Fin m → Bool, Φ (fun i => sg σ i * v i) := by
    intro v
    let e : (Fin m → Bool) → (Fin m → Bool) := fun σ i => if 0 ≤ v i then σ i else !σ i
    have he : Function.Involutive e := by
      intro σ; funext i; simp only [e]; split_ifs <;> simp
    refine Fintype.sum_bijective e he.bijective _ _ (fun σ => ?_)
    congr 1; funext i
    simp only [e, sg]
    by_cases h : 0 ≤ v i
    · rw [abs_of_nonneg h]; simp only [h, if_true]
    · rw [abs_of_neg (not_le.1 h)]; simp only [h, if_false]; cases σ i <;> simp
  -- Step 3: flip invariance of the Gaussian integral
  have hflip : ∀ σ : Fin m → Bool, ∫ v, Φ (fun i => sg σ i * v i) ∂(γm m) = ∫ v, Φ v ∂(γm m) := by
    intro σ
    have hT : Measurable (fun v : Fin m → ℝ => fun i => sg σ i * v i) := by fun_prop
    rw [← integral_map hT.aemeasurable hΦc.aestronglyMeasurable, flip_map]
  -- combine
  unfold EmpiricalRademacherComplexity
  have hRHS : ∫ v, Φ v ∂(γm m) = (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      ∫ v, Φ (fun i => sg σ i * |v i|) ∂(γm m) := by
    rw [← integral_finsetSum _ (fun σ _ => hint _ (by fun_prop)
      (fun v i => by rw [abs_mul, sg_abs, one_mul, abs_abs]))]
    simp_rw [hsym]
    rw [integral_finsetSum _ (fun σ _ => hint _ (by fun_prop)
      (fun v i => by rw [abs_mul, sg_abs, one_mul]))]
    simp_rw [hflip]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hsqrt : Real.sqrt (π / 2) * c = 1 := by
    rw [hc, ← Real.sqrt_mul (by positivity)]
    rw [show π / 2 * (2 / π) = 1 by field_simp]; simp
  calc (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) ''
          (↑G : Set (Z → ℝ)))
      = Real.sqrt (π / 2) * ((1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, c *
        sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) ''
          (↑G : Set (Z → ℝ)))) := by
        rw [← Finset.mul_sum]
        calc _ = (Real.sqrt (π / 2) * c) * ((1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
              sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i : Fin m,
                (if σ i then (1 : ℝ) else -1) * g (S i)) '' (↑G : Set (Z → ℝ)))) := by
                rw [hsqrt, one_mul]
          _ = _ := by ring
    _ ≤ Real.sqrt (π / 2) * ((1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
          ∫ v, Φ (fun i => sg σ i * |v i|) ∂(γm m)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun σ _ => hstep σ
    _ = _ := by rw [← hRHS]
