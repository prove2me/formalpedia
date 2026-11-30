-- Prove2me | solution 1 for EthierKurtz.levy_type_martingale_existence_continuous_drift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:30:33.515149+00:00
-- url     : https://prove2.me/submissions/4341f433-73b2-4aa5-9b42-325cb64869cb

import Mathlib
import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem
import Theorems.hex_0a.hex_43.Thm_EthierKurtz_levy_type_chain_approximation
import Theorems.hex_f6.hex_3e.Thm_EthierKurtz_levy_type_approximate_solutions_tight
import Theorems.hex_4f.hex_0e.Thm_EthierKurtz_process_fdd_compactness

-- ===== Solutions.EN.C2 =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyEN

variable {d : ℕ}

/-- the Lévy weight `|y|²/(1+|y|²)` -/
noncomputable def wt (y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)

lemma wt_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ wt y := by unfold wt; positivity

/-- standard basis vector -/
noncomputable abbrev eb (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)

/-- second directional derivative `∂_v ∂_w u (x)` -/
noncomputable def p2 (u : EuclideanSpace ℝ (Fin d) → ℝ) (x v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ u y w) x v

/-- uniform C² bounds with coordinate second partials -/
structure C2Bnd (u : EuclideanSpace ℝ (Fin d) → ℝ) (A0 A1 A2 : ℝ) : Prop where
  cd : ContDiff ℝ 2 u
  b0 : ∀ x, |u x| ≤ A0
  b1 : ∀ x, ‖fderiv ℝ u x‖ ≤ A1
  b2 : ∀ x i j, |p2 u x (eb i) (eb j)| ≤ A2
  a2 : 0 ≤ A2

lemma diff_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) : Differentiable ℝ u :=
  hu.differentiable (by norm_num)

lemma diff1_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (fderiv ℝ u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

lemma diffw_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (w : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun y => fderiv ℝ u y w) :=
  fun y => ((diff1_of_c2 hu) y).clm_apply (differentiableAt_const w)

lemma vec_expand (v : EuclideanSpace ℝ (Fin d)) : v = ∑ i, v i • eb i := by
  ext k; simp [eb, Pi.single_apply]

lemma d2_expand {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 u x v w = ∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j) := by
  have hw : (fun y => fderiv ℝ u y w) = fun y => ∑ j, w j * fderiv ℝ u y (eb j) := by
    ext y
    conv_lhs => rw [vec_expand w]
    simp [map_sum, map_smul]
  have h1 : fderiv ℝ (fun y => ∑ j, w j * fderiv ℝ u y (eb j)) x =
      ∑ j, w j • fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x := by
    rw [fderiv_fun_sum (fun j _ => ((diffw_of_c2 hu (eb j)) x).const_mul (w j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul ((diffw_of_c2 hu (eb j)) x)]
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x v =
      ∑ i, v i * fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x (eb i) := by
    intro j
    conv_lhs => rw [vec_expand v]
    simp [map_sum, map_smul]
  unfold p2
  rw [hw, h1]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sum_abs_le (v : EuclideanSpace ℝ (Fin d)) : ∑ i, |v i| ≤ d * ‖v‖ := by
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ => by
        have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
    _ = _ := by simp

namespace C2Bnd

variable {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ}

lemma diff (h : C2Bnd u A0 A1 A2) : Differentiable ℝ u := diff_of_c2 h.cd
lemma A0_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A0 := (abs_nonneg _).trans (h.b0 0)
lemma A1_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A1 := (norm_nonneg _).trans (h.b1 0)

lemma p2_bound (h : C2Bnd u A0 A1 A2) (x v w : EuclideanSpace ℝ (Fin d)) :
    |p2 u x v w| ≤ (d : ℝ) ^ 2 * A2 * ‖v‖ * ‖w‖ := by
  rw [d2_expand h.cd]
  have hA2 : ∀ i j, 0 ≤ A2 := fun i j => (abs_nonneg _).trans (h.b2 0 i j)
  calc |∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j)| ≤ ∑ i, ∑ j, |v i| * |w j| * A2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h.b2 x i j) (by positivity)
    _ = (∑ i, |v i|) * (∑ j, |w j|) * A2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (d * ‖v‖) * (d * ‖w‖) * A2 := by
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; simp
        · have := hA2 ⟨0, hd⟩ ⟨0, hd⟩
          refine mul_le_mul_of_nonneg_right (mul_le_mul (sum_abs_le v) (sum_abs_le w)
            (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)) this
    _ = _ := by ring

lemma A2'_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ (d : ℝ) ^ 2 * A2 := by
  have := h.a2; positivity

lemma taylor (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y| ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2 := by
  set K := (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2
  have hK : 0 ≤ K := mul_nonneg h.A2'_nonneg (sq_nonneg _)
  have du := h.diff
  have dq := diffw_of_c2 h.cd y
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • y) y s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const y).const_add x
  -- first derivative of the restriction
  have hψ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y)) (fderiv ℝ u (x + s • y) y) s :=
    fun s => (du (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hψ1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • y) y) (p2 u (x + s • y) y y) s :=
    fun s => by
      have := (dq (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
      unfold p2; exact this
  have hb : ∀ s : ℝ, ‖p2 u (x + s • y) y y‖ ≤ K := fun s => by
    rw [Real.norm_eq_abs]; have := h.p2_bound (x + s • y) y y
    calc _ ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ * ‖y‖ := this
      _ = K := by ring
  -- step 1: the derivative moves by at most K
  have step1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (x + s • y) y - fderiv ℝ u (x + (0 : ℝ) • y) y‖ ≤ K * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hψ1 s).hasDerivWithinAt)
      (fun s _ => hb s)
  -- step 2
  have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y)
      (fderiv ℝ u (x + s • y) y - fderiv ℝ u x y) s := fun s => by
    have := (hψ s).fun_sub ((hasDerivAt_id s).mul_const (fderiv ℝ u x y))
    simpa using this
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y) (C := K)
    (fun s _ => (hF s).hasDerivWithinAt) (fun s hs => by
      have := step1 s (Set.Ico_subset_Icc_self hs)
      simp only [zero_smul, add_zero, sub_zero] at this
      calc _ ≤ K * s := this
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hs.2.le hK
        _ = K := mul_one K) 1 (by simp)
  simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, mul_one] at step2
  rw [Real.norm_eq_abs] at step2
  calc _ = |u (x + y) - fderiv ℝ u x y - u x| := by ring_nf
    _ ≤ K := step2

/-- the jump integrand bound -/
lemma jump_bound (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * wt y := by
  have hA0 := h.A0_nonneg; have hA1 := h.A1_nonneg; have hA2 := h.A2'_nonneg
  have hd : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hDy : |fderiv ℝ u x y| ≤ A1 * ‖y‖ := by
    rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.b1 x) (norm_nonneg _))
  have hr := norm_nonneg y
  unfold wt
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · have e : u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2) =
        (u (x + y) - u x - fderiv ℝ u x y) + fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      field_simp; ring
    rw [e]
    have t1 := h.taylor x y
    have hw : ‖y‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      have hr2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith
      rw [mul_div_assoc', le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖y‖)]
    have hw0 : 0 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by positivity
    have t2 : |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| ≤ A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right (hDy.trans (by nlinarith)) hw0
    calc _ ≤ |u (x + y) - u x - fderiv ℝ u x y| + |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| :=
          abs_add_le _ _
      _ ≤ (d : ℝ) ^ 2 * A2 * (2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) + A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
          gcongr
          exact t1.trans (mul_le_mul_of_nonneg_left hw hA2)
      _ ≤ _ := by nlinarith
  · have hw : (1 : ℝ) / 2 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hd]; nlinarith
    have t3 : |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤ A1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      nlinarith [sq_nonneg (‖y‖ - 1)]
    calc _ ≤ |u (x + y)| + |u x| + |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| := by
          have := abs_sub (u (x + y) - u x) (fderiv ℝ u x y / (1 + ‖y‖ ^ 2))
          have := abs_sub (u (x + y)) (u x)
          linarith
      _ ≤ A0 + A0 + A1 := by gcongr <;> [exact h.b0 _; exact h.b0 _]
      _ ≤ _ := by nlinarith

end C2Bnd

end LevyEN

end

-- ===== Solutions.EN.Gen =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyEN

variable {d : ℕ}

lemma C2Bnd_of_cs {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ A0 A1 A2, C2Bnd f A0 A1 A2 := by
  obtain ⟨B0, hB0⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨B1, hB1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hij : ∀ i j : Fin d, ∃ B, ∀ x, ‖p2 f x (eb i) (eb j)‖ ≤ B := fun i j => by
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (eb j)) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hc : Continuous (fun x => p2 f x (eb i) (eb j)) :=
      (hq.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport (fun x => p2 f x (eb i) (eb j)) :=
      (hfc.fderiv_apply (𝕜 := ℝ) (eb j)).fderiv_apply (𝕜 := ℝ) (eb i)
    exact hs.exists_bound_of_continuous hc
  choose B hB using hij
  refine ⟨B0, B1, ∑ i, ∑ j, max (B i j) 0, ⟨hf.of_le (by norm_cast), fun x => ?_, fun x => hB1 x,
    fun x i j => ?_, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _⟩⟩
  · rw [← Real.norm_eq_abs]; exact hB0 x
  · rw [← Real.norm_eq_abs]
    refine (hB i j x).trans ((le_max_left _ (0:ℝ)).trans ?_)
    calc max (B i j) 0 ≤ ∑ j', max (B i j') 0 :=
          Finset.single_le_sum (f := fun j' => max (B i j') 0) (fun j' _ => le_max_right _ _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', max (B i' j') 0 := Finset.single_le_sum (f := fun i' => ∑ j', max (B i' j') 0)
          (fun i' _ => Finset.sum_nonneg fun j' _ => le_max_right _ _) (Finset.mem_univ i)

/-- the generator as a space-time function -/
noncomputable def Lop
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  EthierKurtz.levyTypeOperator a b ν f z.1 z.2

/-- the jump integrand -/
noncomputable def jint (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)

lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

lemma Lop_bound_C2 {M Mν : ℝ} (hM : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hMν : ∀ z, |∫ y in Set.univ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ Mν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd f A0 A1 A2) :
    ∀ z, |Lop a b ν f z| ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) + A1 * M +
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Mν := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  have hA1 := h.A1_nonneg
  have hA2 := h.a2
  set Cj := 4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)
  have hCj : 0 ≤ Cj := by have := h.A0_nonneg; positivity
  intro z
  unfold Lop EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
  have hjump : |∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2))| ≤ Cj * Mν := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hfinite (z.1, z.2)).const_mul Cj)
      (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; have := h.jump_bound z.2 y; unfold wt at this; exact this
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hCj
      have := hMν (z.1, z.2); rw [setIntegral_univ] at this; exact (le_abs_self _).trans this
  have hdiff : |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
      ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((coord_le _ i j).trans (hM _).1) (h.b2 z.2 i j) (abs_nonneg _) hM0
  have hdrift : |fderiv ℝ f z.2 (b (z.1, z.2))| ≤ A1 * M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f z.2).le_opNorm _).trans (mul_le_mul (h.b1 _) (hM _).2 (norm_nonneg _) hA1)
  calc _ ≤ |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
        + |fderiv ℝ f z.2 (b (z.1, z.2))|
        + |∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2))| := by
          refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

lemma Lop_bound (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ z, |Lop a b ν f z| ≤ C := by
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  obtain ⟨A0, A1, A2, h⟩ := C2Bnd_of_cs hf hfc
  have hb := Lop_bound_C2 (a := a) (b := b) hM hfinite hMν h
  exact ⟨_, (abs_nonneg _).trans (hb (0, 0)), hb⟩

/-- the weighted jump kernel `w(y) ν_z(dy)` -/
noncomputable def wk (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞))

lemma wk_apply (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    wk ν z s = ENNReal.ofReal (∫ y in s, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) := by
  rw [wk, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal (hfinite z).integrableOn
    (ae_of_all _ fun y => by positivity)]
  rfl

lemma measurable_Lop (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (Lop a b ν f) := by
  -- the kernel
  let κ : ProbabilityTheory.Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    ⟨wk ν, Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [wk_apply hfinite _ hs]
      exact ENNReal.measurable_ofReal.comp (hsetwise s hs).1.measurable⟩
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  have : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨ENNReal.ofReal Mν, ENNReal.ofReal_lt_top, fun z => by
    show wk ν z Set.univ ≤ _
    rw [wk_apply hfinite z MeasurableSet.univ]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hMν z))⟩⟩
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  set φ : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => jint f p.1.2 p.2 / wt p.2
  have hφ : StronglyMeasurable φ := by
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.div ?_ ?_
    · unfold jint
      refine Continuous.measurable ?_
      refine ((hf.continuous.comp (by fun_prop)).sub (hf.continuous.comp (by fun_prop))).sub ?_
      refine Continuous.div ?_ (by fun_prop) (fun p => by positivity)
      exact (hD1.comp (by fun_prop)).clm_apply (by fun_prop)
    · unfold wt; exact Continuous.measurable (Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity))
  have hJ : Measurable (fun z => ∫ y, φ (z, y) ∂(κ z)) :=
    (hφ.integral_kernel_prod_right').measurable
  have hJeq : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), ∫ y, φ (z, y) ∂(κ z) =
      ∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2)) := by
    intro z
    show ∫ y, φ (z, y) ∂(wk ν z) = _
    rw [wk, integral_withDensity_eq_integral_smul (by unfold wt; fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [φ, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (wt_nonneg y)]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [jint]
    · have : wt y ≠ 0 := by unfold wt; positivity
      unfold jint
      field_simp
  -- diffusion part
  have hcoord : ∀ i j : Fin d, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (a z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp ha
  have hD2 : ∀ v w, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) := by
    intro v w
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp measurable_snd
  have hDb : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 (b z)) := by
    have hc : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        p.1 p.2) := by fun_prop
    exact hc.measurable.comp ((hD1.measurable.comp measurable_snd).prodMk hb)
  have e : Lop a b ν f = fun z => (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a z (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1)) +
      fderiv ℝ f z.2 (b z) + ∫ y, φ (z, y) ∂(κ z) := by
    funext z
    rw [hJeq]; rfl
  rw [e]
  refine ((measurable_const.mul ?_).add hDb).add hJ
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (hcoord i j).mul (hD2 _ _)

end

end LevyEN

end

-- ===== Solutions.EN.LCont =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace LevyEN

variable {d : ℕ}

lemma integrable_jint {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd u A0 A1 A2) (z) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => jint u x y) (ν z) := by
  refine Integrable.mono' ((hfinite z).const_mul (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2))) ?_
    (ae_of_all _ fun y => ?_)
  · have hc : Continuous u := h.cd.continuous
    unfold jint
    refine Continuous.aestronglyMeasurable ?_
    refine ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).sub ?_
    exact Continuous.div ((fderiv ℝ u x).continuous) (by fun_prop) (fun y => by positivity)
  · rw [Real.norm_eq_abs]; have := h.jump_bound x y; unfold wt at this; exact this

/-- integrals of a bounded measurable function against a setwise continuous family of finite
measures depend continuously on the parameter -/
lemma continuous_integral_setwise {Z : Type*} [TopologicalSpace Z]
    (m : Z → Measure (EuclideanSpace ℝ (Fin d))) [∀ z, IsFiniteMeasure (m z)]
    (hc : ∀ s, MeasurableSet s → Continuous (fun z => (m z).real s)) (B : ℝ)
    (hB : ∀ z, (m z).real Set.univ ≤ B)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : Measurable ψ) (C : ℝ) (hψb : ∀ y, |ψ y| ≤ C) :
    Continuous (fun z => ∫ y, ψ y ∂(m z)) := by
  set ψk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k y => (⌊((k : ℝ) + 1) * ψ y⌋ : ℝ) / ((k : ℝ) + 1)
    with hψk
  have hk1 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hdiff : ∀ k y, |ψ y - ψk k y| ≤ 1 / ((k : ℝ) + 1) := by
    intro k y
    have h1 := Int.floor_le (((k : ℝ) + 1) * ψ y)
    have h2 := Int.lt_floor_add_one (((k : ℝ) + 1) * ψ y)
    have e : ψ y - ψk k y = (((k : ℝ) + 1) * ψ y - ⌊((k : ℝ) + 1) * ψ y⌋) / ((k : ℝ) + 1) := by
      simp only [hψk]; field_simp
    rw [e, abs_div, abs_of_pos (hk1 k)]
    refine div_le_div_of_nonneg_right ?_ (hk1 k).le
    rw [abs_le]; constructor <;> linarith
  have hmk : ∀ k, Measurable (ψk k) := fun k => by
    have : Measurable (fun y => ⌊((k : ℝ) + 1) * ψ y⌋) := Int.measurable_floor.comp (measurable_const.mul hψ)
    exact (measurable_from_top.comp this).div_const _
  have hbk : ∀ k y, |ψk k y| ≤ C + 1 := fun k y => by
    have := hdiff k y
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (hk1 k)]; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    calc |ψk k y| = |ψ y - (ψ y - ψk k y)| := by ring_nf
      _ ≤ |ψ y| + |ψ y - ψk k y| := abs_sub _ _
      _ ≤ C + 1 := by linarith [hψb y]
  have hint : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ), Measurable g → (∀ y, |g y| ≤ K) →
      ∀ z, Integrable g (m z) := fun g K hg hgb z =>
    Integrable.of_bound (C := K) hg.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hgb y)
  -- each approximant integrates continuously
  have hck : ∀ k, Continuous (fun z => ∫ y, ψk k y ∂(m z)) := by
    intro k
    set N : ℕ := ⌈((k : ℝ) + 1) * |C| ⌉₊ + 1
    have hsum : ∀ y, ψk k y = ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (Set.indicator {y | ⌊((k : ℝ) + 1) * ψ y⌋ = j} (fun _ => (j : ℝ) / ((k : ℝ) + 1)) y) := by
      intro y
      have hmem : ⌊((k : ℝ) + 1) * ψ y⌋ ∈ Finset.Icc (-(N : ℤ)) N := by
        have hb := hψb y
        have hC : |((k : ℝ) + 1) * ψ y| ≤ ((k : ℝ) + 1) * |C| := by
          rw [abs_mul, abs_of_pos (hk1 k)]
          exact mul_le_mul_of_nonneg_left (hb.trans (le_abs_self C)) (hk1 k).le
        have hN : ((k : ℝ) + 1) * |C| ≤ (N : ℝ) := by
          have := Nat.le_ceil (((k : ℝ) + 1) * |C|)
          simp only [N]; push_cast; linarith
        rw [Finset.mem_Icc]
        constructor
        · rw [Int.le_floor]; push_cast
          linarith [neg_abs_le (((k : ℝ) + 1) * ψ y)]
        · rw [← Int.cast_le (R := ℝ)]
          exact (Int.floor_le _).trans ((le_abs_self _).trans (hC.trans hN))
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · simp [Set.indicator, hψk]
      · intro j _ hj
        simp only [Set.indicator, Set.mem_ofPred_eq]
        rw [if_neg (fun h => hj h.symm)]
    have hmeas : ∀ j : ℤ, MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ⌊((k : ℝ) + 1) * ψ y⌋ = j} :=
      fun j => (Int.measurable_floor.comp (measurable_const.mul hψ)) (measurableSet_singleton j)
    have heq : (fun z => ∫ y, ψk k y ∂(m z)) = fun z => ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (j : ℝ) / ((k : ℝ) + 1) * (m z).real {y | ⌊((k : ℝ) + 1) * ψ y⌋ = j} := by
      funext z
      simp_rw [hsum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_indicator_const _ (hmeas j), smul_eq_mul, mul_comm]
      · intro j _
        exact (integrable_const _).indicator (hmeas j)
    rw [heq]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hc _ (hmeas j))
  have hU : TendstoUniformly (fun k z => ∫ y, ψk k y ∂(m z)) (fun z => ∫ y, ψ y ∂(m z)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((max B 0 + 1) / ε)
    refine eventually_atTop.mpr ⟨K, fun k hk z => ?_⟩
    rw [Real.dist_eq, ← integral_sub (hint ψ C hψ hψb z) (hint _ (C + 1) (hmk k) (hbk k) z)]
    have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
    calc |∫ y, (ψ y - ψk k y) ∂(m z)| ≤ ∫ y, 1 / ((k : ℝ) + 1) ∂(m z) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs]; exact hdiff k y
      _ = (m z).real Set.univ * (1 / ((k : ℝ) + 1)) := by rw [integral_const, smul_eq_mul]
      _ ≤ max B 0 * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right ((hB z).trans (le_max_left _ _)) (by positivity)
      _ < ε := by
          rw [div_lt_iff₀ hε] at hK
          rw [mul_one_div, div_lt_iff₀ (hk1 k)]
          nlinarith [le_max_right B 0]
  exact hU.continuous (Frequently.of_forall hck)


lemma fderiv_fderiv_apply_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (z u w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ f y w) z u = fderiv ℝ (fderiv ℝ f) z u w := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd z) (differentiableAt_const w)]
  simp

/-- translation differences of a test function have small `C²` bounds -/
lemma c2_translate {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) : ∃ η > 0, ∀ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ < η →
      C2Bnd (fun w => f (w + δ) - f w) ε ε ε := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_cast)
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD2c : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hD2c.continuous_fderiv (by simp)
  have u0 := Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf.continuous) ε hε
  have u1 := Metric.uniformContinuous_iff.mp ((hfc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hD1) ε hε
  set G2 : EuclideanSpace ℝ (Fin d) → (Fin d × Fin d → ℝ) :=
    fun x ij => fderiv ℝ (fderiv ℝ f) x (eb ij.1) (eb ij.2) with hG2
  have hG2c : Continuous G2 := continuous_pi fun ij => (hD2.clm_apply continuous_const).clm_apply continuous_const
  have hG2s : HasCompactSupport G2 := by
    refine hfc.mono' ?_
    intro x hx
    by_contra hxs
    apply hx
    have h1 : x ∉ tsupport (fderiv ℝ f) := fun h => hxs (tsupport_fderiv_subset ℝ h)
    have h2 : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h => h1 (tsupport_fderiv_subset ℝ h)
    funext ij
    simp [hG2, image_eq_zero_of_notMem_tsupport h2]
  have u2 := Metric.uniformContinuous_iff.mp (hG2s.uniformContinuous_of_continuous hG2c) ε hε
  obtain ⟨η0, hη0, h0⟩ := u0
  obtain ⟨η1, hη1, h1⟩ := u1
  obtain ⟨η2, hη2, h2⟩ := u2
  refine ⟨min η0 (min η1 η2), by positivity, fun δ hδ => ?_⟩
  have hδ0 : ‖δ‖ < η0 := hδ.trans_le (min_le_left _ _)
  have hδ1 : ‖δ‖ < η1 := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ2 : ‖δ‖ < η2 := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdist : ∀ w, dist (w + δ) w < min η0 (min η1 η2) := fun w => by
    rw [dist_eq_norm, add_sub_cancel_left]; exact hδ
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : fderiv ℝ (fun w => f (w + δ) - f w) = fun w => fderiv ℝ f (w + δ) - fderiv ℝ f w := by
    funext w
    have hd1 : DifferentiableAt ℝ (fun w => f (w + δ)) w :=
      (hdiff (w + δ)).comp w (differentiableAt_id.add_const δ)
    rw [fderiv_fun_sub hd1 (hdiff w), fderiv_comp_add_right]
  have hDd : Differentiable ℝ (fderiv ℝ f) := hD2c.differentiable (by simp)
  have hg2 : fderiv ℝ (fderiv ℝ (fun w => f (w + δ) - f w)) =
      fun w => fderiv ℝ (fderiv ℝ f) (w + δ) - fderiv ℝ (fderiv ℝ f) w := by
    rw [hg1]; funext w
    have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ f (w + δ)) w :=
      (hDd (w + δ)).comp w (differentiableAt_id.add_const δ)
    rw [fderiv_fun_sub hd1 (hDd w), fderiv_comp_add_right (f := fderiv ℝ f)]
  have hgc : ContDiff ℝ 2 (fun w => f (w + δ) - f w) :=
    (hf2.comp (contDiff_id.add contDiff_const)).sub hf2
  refine ⟨hgc, fun w => ?_, fun w => ?_, fun w i j => ?_, hε.le⟩
  · have := h0 (hdist w |>.trans_le (min_le_left _ _)); rw [Real.dist_eq] at this; exact this.le
  · rw [hg1]
    have := h1 (hdist w |>.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [dist_eq_norm] at this; exact this.le
  · unfold p2
    rw [fderiv_fderiv_apply_eq hgc, hg2]
    have := h2 (hdist w |>.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hc := (dist_le_pi_dist (G2 (w + δ)) (G2 w) (i, j)).trans this.le
    rw [Real.dist_eq] at hc
    simpa [hG2] using hc

lemma jint_translate (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Differentiable ℝ f)
    (δ x y : EuclideanSpace ℝ (Fin d)) :
    jint (fun w => f (w + δ) - f w) x y = jint f (x + δ) y - jint f x y := by
  have hg1 : fderiv ℝ (fun w => f (w + δ) - f w) x = fderiv ℝ f (x + δ) - fderiv ℝ f x := by
    have hd1 : DifferentiableAt ℝ (fun w => f (w + δ)) x :=
      (hf (x + δ)).comp x (differentiableAt_id.add_const δ)
    rw [fderiv_fun_sub hd1 (hf x), fderiv_comp_add_right]
  unfold jint
  rw [hg1]
  simp only [ContinuousLinearMap.sub_apply]
  rw [add_right_comm x y δ]
  ring

/-- the weighted jump kernel integral representation -/
lemma integral_jint_eq_wk {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (z) :
    ∫ y, jint u x y / wt y ∂(wk ν z) = ∫ y, jint u x y ∂(ν z) := by
  rw [wk, integral_withDensity_eq_integral_smul (by unfold wt; fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (wt_nonneg y)]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [jint]
  · have : wt y ≠ 0 := by unfold wt; positivity
    field_simp

section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

/-- the jump part of the generator is jointly continuous -/
lemma continuous_jump
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ∫ y, jint f z.2 y ∂(ν z)) := by
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  have hwk : ∀ z s, MeasurableSet s → (wk ν z).real s = ∫ y in s, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) :=
    fun z s hs => by
      rw [Measure.real, wk_apply hfinite z hs, ENNReal.toReal_ofReal]
      exact setIntegral_nonneg hs fun y _ => by positivity
  have : ∀ z, IsFiniteMeasure (wk ν z) := fun z => ⟨by
    rw [wk_apply hfinite z MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨A0, A1, A2, hC⟩ := C2Bnd_of_cs hf hfc
  set Cj := 4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hΦ : ∀ x0, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ∫ y, jint f x0 y ∂(ν z)) := by
    intro x0
    have hψm : Measurable (fun y => jint f x0 y / wt y) := by
      have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
      refine Measurable.div ?_ ?_
      · unfold jint
        refine Continuous.measurable ?_
        refine ((hf.continuous.comp (by fun_prop)).sub continuous_const).sub ?_
        exact Continuous.div ((fderiv ℝ f x0).continuous) (by fun_prop) (fun p => by positivity)
      · unfold wt; exact Continuous.measurable (Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity))
    have hψb : ∀ y, |jint f x0 y / wt y| ≤ Cj := fun y => by
      rcases eq_or_ne y 0 with rfl | hy
      · simp [jint, wt]; have := hC.A0_nonneg; have := hC.A1_nonneg; have := hC.A2'_nonneg; positivity
      · have hw : 0 < wt y := by unfold wt; positivity
        rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
        exact hC.jump_bound x0 y
    have := continuous_integral_setwise (wk ν) (fun s hs => by
        simp_rw [hwk _ s hs]; exact (hsetwise s hs).1) Mν
      (fun z => by rw [hwk z _ MeasurableSet.univ]; exact (le_abs_self _).trans (hMν z))
      _ hψm Cj hψb
    simp_rw [integral_jint_eq_wk] at this
    exact this
  rw [Metric.continuous_iff]
  intro z0 ε hε
  set K : ℝ := (4 + 3 + 2 * (d : ℝ) ^ 2) * (Mν + 1)
  have hK : 0 < K := by positivity
  obtain ⟨η1, hη1, hη1'⟩ := c2_translate hf hfc (ε / 2 / K) (by positivity)
  obtain ⟨η2, hη2, hη2'⟩ := Metric.continuous_iff.mp (hΦ z0.2) z0 (ε / 2) (by positivity)
  refine ⟨min η1 η2, by positivity, fun z hz => ?_⟩
  have hz1 : ‖z.2 - z0.2‖ < η1 := by
    have : dist z.2 z0.2 ≤ dist z z0 := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [← dist_eq_norm]; exact this.trans_lt (hz.trans_le (min_le_left _ _))
  have hz2 : dist z z0 < η2 := hz.trans_le (min_le_right _ _)
  have hB := hη1' (z.2 - z0.2) hz1
  have hrw : ∀ y, jint f z.2 y = jint f z0.2 y + jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y := by
    intro y; rw [jint_translate f hdiff, show z0.2 + (z.2 - z0.2) = z.2 by abel]; ring
  have hint1 := integrable_jint hfinite hC z z0.2
  have hint2 := integrable_jint hfinite hB z z0.2
  have e1 : ∫ y, jint f z.2 y ∂(ν z) = ∫ y, jint f z0.2 y ∂(ν z) +
      ∫ y, jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y ∂(ν z) := by
    simp_rw [hrw]; exact integral_add hint1 hint2
  have hsmall : |∫ y, jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y ∂(ν z)| ≤
      (4 + 3 + 2 * (d : ℝ) ^ 2) * (ε / 2 / K) * Mν := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hfinite z).const_mul ((4 + 3 + 2 * (d : ℝ) ^ 2) * (ε / 2 / K)))
      (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      have := hB.jump_bound z0.2 y; unfold wt at this
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hMν z; rw [setIntegral_univ] at this; exact (le_abs_self _).trans this
  have hK2 : (4 + 3 + 2 * (d : ℝ) ^ 2) * (ε / 2 / K) * Mν < ε / 2 := by
    have : (4 + 3 + 2 * (d : ℝ) ^ 2) * (ε / 2 / K) * Mν = ε / 2 * (Mν / (Mν + 1)) := by
      simp only [K]; field_simp
    rw [this]
    have : Mν / (Mν + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have h2 := hη2' z hz2
  rw [Real.dist_eq] at h2 ⊢
  rw [e1]
  calc |∫ y, jint f z0.2 y ∂(ν z) + ∫ y, jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y ∂(ν z) -
        ∫ y, jint f z0.2 y ∂(ν z0)| ≤ |∫ y, jint f z0.2 y ∂(ν z) - ∫ y, jint f z0.2 y ∂(ν z0)| +
        |∫ y, jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y ∂(ν z)| := by
          rw [show ∀ p q r : ℝ, p + q - r = (p - r) + q from fun p q r => by ring]
          exact abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h2 (hsmall.trans hK2.le)
    _ = ε := by ring

/-- the generator applied to a test function is jointly continuous -/
lemma continuous_Lop (ha : Continuous a) (hb : Continuous b)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Continuous (Lop a b ν f) := by
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hJ := continuous_jump (ν := ν) hfinite hsetwise hf hfc
  have hD2 : ∀ v w, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) := by
    intro v w
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd
  have e : Lop a b ν f = fun z => (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a z (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1)) +
      fderiv ℝ f z.2 (b z) + ∫ y, jint f z.2 y ∂(ν z) := by
    funext z; rfl
  rw [e]
  refine ((continuous_const.mul ?_).add ?_).add hJ
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine Continuous.mul ?_ (hD2 _ _)
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.comp ha
  · exact (hD1.comp continuous_snd).clm_apply hb

end

end LevyEN

end

-- ===== Solutions.EN.Limit =====
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace LevyEN

variable {d : ℕ}

lemma measurable_time_comp {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) :
    Measurable (fun p : ℝ × Ω => G p.1 (X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => X p.1.toNNReal p.2) :=
    hX.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  exact hGm.comp (measurable_fst.prodMk h1)

/-- Fubini for the time integral in the martingale-problem functional -/
lemma integral_time_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ)
    (hHb : ∀ w, |H w| ≤ CH) (s t : ℝ) (hst : s ≤ t) :
    ∫ w, (∫ u in s..t, G u (X u.toNNReal w)) * H w ∂P =
      ∫ u in Set.Ioc s t, ∫ w, G u (X u.toNNReal w) * H w ∂P := by
  have hm := measurable_time_comp X hX G hGm
  have hF : Integrable (Function.uncurry fun (w : Ω) (u : ℝ) => G u (X u.toNNReal w) * H w)
      (P.prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound ?_ (CG * CH) (ae_of_all _ fun p => ?_)
    · exact ((hm.comp measurable_swap).mul (hHm.comp measurable_fst)).aestronglyMeasurable
    · obtain ⟨w, u⟩ := p
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) (le_trans (abs_nonneg _) (hGb 0 0))
  rw [← integral_integral_swap hF]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hst, integral_mul_const]

/-- convergence of the time-integral term under finite-dimensional convergence -/
lemma tendsto_time_integral {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (hGc : ∀ u, Continuous (G u)) (CG : ℝ) (hGb : ∀ u x, |G u x| ≤ CG)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (s t : ℝ) (hst : s ≤ t) :
    Tendsto (fun n => ∫ w, (∫ u in s..t, G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, (∫ u in s..t, G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hCG0 : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  have hHmX : ∀ n, Measurable (fun w => ∏ i, hh i (X n (r i) w)) := fun n =>
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp ((hX n).comp (measurable_const.prodMk measurable_id))
  have hHmY : Measurable (fun w => ∏ i, hh i (Y (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hY.comp (measurable_const.prodMk measurable_id))
  rw [show (fun n => ∫ w, (∫ u in s..t, G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n) =
      fun n => ∫ u in Set.Ioc s t, ∫ w, G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w) ∂P n from
      funext fun n => integral_time_swap (P n) (X n) (hX n) G hGm CG hGb _ (hHmX n) CH
        (fun w => hHb _) s t hst]
  rw [integral_time_swap Q Y hY G hGm CG hGb _ hHmY CH (fun w => hHb _) s t hst]
  refine tendsto_integral_of_dominated_convergence (fun _ => CG * CH) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
  · -- measurability in `u`
    have hm := measurable_time_comp (X n) (hX n) G hGm
    have : Measurable (Function.uncurry fun (u : ℝ) (w : Ωs n) =>
        G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w)) :=
      hm.mul ((hHmX n).comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := P n)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ w, |G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w)| ∂P n ≤ ∫ w, CG * CH ∂P n :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun w => by
              simp only [abs_mul]; exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) hCG0)
      _ = CG * CH := by simp
  · -- finite-dimensional convergence at times `(u, r)`
    let F : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => G u (x 0) * ∏ i, hh i (x i.succ), by
          refine ((hGc u).comp (continuous_apply 0)).mul (continuous_finset_prod _ fun i _ => ?_)
          exact (hh i).continuous.comp (continuous_apply _)⟩ (2 * (CG * CH)) (fun x y => by
          simp only [ContinuousMap.coe_mk, Real.dist_eq]
          refine (abs_sub _ _).trans ?_
          have h1 : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
              |G u (z 0) * ∏ i, hh i (z i.succ)| ≤ CG * CH := fun z => by
            rw [abs_mul]; exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) hCG0
          linarith [h1 x, h1 y])
    have := hfdd (k + 1) (Fin.cons u.toNNReal r) F
    simpa [F, Fin.cons_zero, Fin.cons_succ] using this

lemma measurable_time_integral {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (s t : ℝ) (hst : s ≤ t) :
    StronglyMeasurable (fun w => ∫ u in s..t, G u (X u.toNNReal w)) := by
  have hm := measurable_time_comp X hX G hGm
  simp_rw [intervalIntegral.integral_of_le hst]
  exact hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc s t))

lemma abs_time_integral_le (g : ℝ → ℝ) (CG : ℝ) (hg : ∀ u, |g u| ≤ CG) (s t : ℝ) (hst : s ≤ t) :
    |∫ u in s..t, g u| ≤ CG * (t - s) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := g) (C := CG)
    (fun u _ => by rw [Real.norm_eq_abs]; exact hg u)
  have e : |t - s| = t - s := abs_of_nonneg (sub_nonneg.mpr hst)
  rw [Real.norm_eq_abs, e] at this; exact this

lemma integrable_mp_integrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ)
    (hfb : ∀ x, |f x| ≤ Cf) (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Integrable (fun w => (f (X t w) - f (X s w) -
      ∫ u in (s : ℝ)..(t : ℝ), G u (X u.toNNReal w)) * H w) P := by
  have hXt : ∀ τ, Measurable (X τ) := fun τ => hX.comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound ?_ ((Cf + Cf + CG * ((t : ℝ) - s)) * CH) (ae_of_all _ fun w => ?_)
  · refine AEStronglyMeasurable.mul ?_ hHm.aestronglyMeasurable
    refine ((hf.measurable.comp (hXt t)).sub (hf.measurable.comp (hXt s))).aestronglyMeasurable.sub ?_
    exact (measurable_time_integral X hX G hGm s t hst).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hCH : 0 ≤ CH := le_trans (abs_nonneg _) (hHb w)
    refine mul_le_mul_of_nonneg_right ?_ hCH |>.trans' (mul_le_mul_of_nonneg_left (hHb w) (abs_nonneg _))
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfb _) (hfb _))) ?_)
    exact abs_time_integral_le _ CG (fun u => hGb _ _) s t hst

/-- convergence of a single-time term under finite-dimensional convergence -/
lemma tendsto_point_term {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (τ : ℝ≥0) :
    Tendsto (fun n => ∫ w, f (X n τ w) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, f (Y τ w) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  let F : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => f (x 0) * ∏ i, hh i (x i.succ), by
        refine (hf.comp (continuous_apply 0)).mul (continuous_finset_prod _ fun i _ => ?_)
        exact (hh i).continuous.comp (continuous_apply _)⟩ (2 * (Cf * CH)) (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        refine (abs_sub _ _).trans ?_
        have h1 : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
            |f (z 0) * ∏ i, hh i (z i.succ)| ≤ Cf * CH := fun z => by
          rw [abs_mul]; exact mul_le_mul (hfb _) (hHb _) (abs_nonneg _) hCf0
        linarith [h1 x, h1 y])
  have := hfdd (k + 1) (Fin.cons τ r) F
  simpa [F, Fin.cons_zero, Fin.cons_succ] using this


lemma mp_integral_split {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hZ : Measurable (fun z : ℝ≥0 × Ω => Z z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ)
    (hfb : ∀ x, |f x| ≤ Cf) (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (f (Z t w) - f (Z s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) *
        ∏ i, hh i (Z (r i) w) ∂ρ =
      ∫ w, f (Z t w) * ∏ i, hh i (Z (r i) w) ∂ρ - ∫ w, f (Z s w) * ∏ i, hh i (Z (r i) w) ∂ρ -
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) * ∏ i, hh i (Z (r i) w) ∂ρ := by
  have hst' : (s : ℝ) ≤ t := hst
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hHm : Measurable (fun w => ∏ i, hh i (Z (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hZ.comp (measurable_const.prodMk measurable_id))
  have hZt : ∀ τ, Measurable (Z τ) := fun τ => hZ.comp (measurable_const.prodMk measurable_id)
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  have hi : ∀ τ, Integrable (fun w => f (Z τ w) * ∏ i, hh i (Z (r i) w)) ρ := fun τ =>
    Integrable.of_bound ((hf.measurable.comp (hZt τ)).mul hHm).aestronglyMeasurable (Cf * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfb _) (hHb _) (abs_nonneg _) hCf0)
  have hj : Integrable (fun w => (∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) *
      ∏ i, hh i (Z (r i) w)) ρ :=
    Integrable.of_bound (((measurable_time_integral Z hZ G hGm s t hst').aestronglyMeasurable).mul
      hHm.aestronglyMeasurable) (CG * ((t : ℝ) - s) * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_time_integral_le _ CG (fun u => hGb _ _) s t hst') (hHb _)
          (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) (hGb 0 0)) (sub_nonneg.mpr hst')))
  simp_rw [sub_mul]
  rw [integral_sub ?_ hj, integral_sub (hi t) (hi s)]
  exact (hi t).sub (hi s)

/-- convergence of the full martingale-problem functional -/
lemma tendsto_mp_functional {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (hGc : ∀ u, Continuous (G u)) (CG : ℝ) (hGb : ∀ u x, |G u x| ≤ CG)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, (f (Y t w) - f (Y s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  have hst' : (s : ℝ) ≤ t := hst
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  rw [show (fun n => ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n) =
      fun n => ∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n from
      funext fun n => mp_integral_split (P n) (X n) (hX n) G hGm CG hGb f hf Cf hfb s t hst k r hh,
      mp_integral_split Q Y hY G hGm CG hGb f hf Cf hfb s t hst k r hh]
  refine ((tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh t).sub
    (tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh s)).sub ?_
  exact tendsto_time_integral P X hX Q Y hY hfdd G hGm hGc CG hGb k r hh s t hst'

end LevyEN

end

-- ===== Solutions.EN.Sketch =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyEN

theorem en_main (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Continuous b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X := by
  have hpsd : ∀ z u, 0 ≤ inner ℝ u (a z u) := fun z u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hpos z u hu).le
  obtain ⟨Ωs, mΩ, P, X, hP, hXm, h0, ht1, hc1, happ⟩ :=
    EthierKurtz.levy_type_chain_approximation d a b ν ha.measurable hb.measurable hbounded hsym hpsd
      hfinite hsetwise μ
  letI := mΩ
  haveI := hP
  obtain ⟨htight, hcont⟩ := EthierKurtz.levy_type_approximate_solutions_tight d a b ν ha.measurable
    hb.measurable hbounded hfinite hsetwise μ Ωs P X hXm h0 ht1 hc1 happ
  obtain ⟨φ, hφ, Ω', m', Q, hQ, Y, hYm, hfdd⟩ :=
    EthierKurtz.process_fdd_compactness Ωs P X hXm htight hcont
  letI := m'
  haveI := hQ
  refine ⟨Ω', m', Q, hQ, Y, hYm, ?_, ?_⟩
  · -- initial law
    have hY0 : Measurable (Y 0) := hYm.comp (measurable_const.prodMk measurable_id)
    haveI : IsProbabilityMeasure (Measure.map (Y 0) Q) := Measure.isProbabilityMeasure_map hY0.aemeasurable
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    set F1 : (Fin 1 → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
      F.compContinuous ⟨fun v => v 0, continuous_apply 0⟩
    have hlim := hfdd 1 (fun _ => 0) F1
    have hconst : ∀ n, ∫ w, F1 (fun _ => X (φ n) 0 w) ∂P (φ n) = ∫ x, F x ∂μ := by
      intro n
      have hX0 : Measurable (X (φ n) 0) := (hXm (φ n)).comp (measurable_const.prodMk measurable_id)
      rw [← h0 (φ n), integral_map hX0.aemeasurable F.continuous.aestronglyMeasurable]
      rfl
    simp_rw [hconst] at hlim
    rw [integral_map hY0.aemeasurable F.continuous.aestronglyMeasurable]
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  · -- martingale property
    intro f hf hfc s t hst k r hr h
    show ∫ w, (f (Y t w) - f (Y s w) - ∫ u in (s : ℝ)..(t : ℝ),
      Lop a b ν f (u.toNNReal, Y u.toNNReal w)) * ∏ i, h i (Y (r i) w) ∂Q = 0
    let G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun u x => Lop a b ν f (u.toNNReal, x)
    have hLc := continuous_Lop (ν := ν) ha hb hfinite hsetwise hf hfc
    have hGc2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2) :=
      hLc.comp (continuous_real_toNNReal.prodMap continuous_id)
    have hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2) := hGc2.measurable
    have hGcu : ∀ u, Continuous (G u) := fun u =>
      hLc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨CG, -, hCG⟩ := Lop_bound (a := a) (b := b) (ν := ν) hbounded hfinite hsetwise hf hfc
    have hGb : ∀ u x, |G u x| ≤ CG := fun u x => hCG (u.toNNReal, x)
    obtain ⟨Cf, hCf⟩ := hfc.exists_bound_of_continuous hf.continuous
    have hfb : ∀ x, |f x| ≤ Cf := fun x => by rw [← Real.norm_eq_abs]; exact hCf x
    have hXφ : ∀ n, Measurable (fun z : ℝ≥0 × Ωs (φ n) => X (φ n) z.1 z.2) := fun n => hXm (φ n)
    have hlim := tendsto_mp_functional (Ωs := fun n => Ωs (φ n)) (fun n => P (φ n)) (fun n => X (φ n)) hXφ Q Y hYm
      hfdd G hGm hGcu CG hGb f hf.continuous Cf hfb s t hst k r h
    -- normalise the history functions
    set c : Fin k → ℝ := fun i => max 1 ‖h i‖ with hc
    have hc1 : ∀ i, 1 ≤ c i := fun i => le_max_left _ _
    have hc0 : ∀ i, 0 < c i := fun i => lt_of_lt_of_le one_pos (hc1 i)
    set h' : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ := fun i => (c i)⁻¹ • h i with hh'
    have hh'n : ∀ i, ‖h' i‖ ≤ 1 := fun i => by
      rw [hh', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hc0 i), inv_mul_le_iff₀ (hc0 i), mul_one]
      exact le_max_right _ _
    have hprod : ∀ w : ℝ≥0 → EuclideanSpace ℝ (Fin d),
        ∏ i, h i (w (r i)) = (∏ i, c i) * ∏ i, h' i (w (r i)) := by
      intro w
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hh', BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [(hc0 i).ne']
    have hzero : Tendsto (fun n => ∫ w, (f (X (φ n) t w) - f (X (φ n) s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X (φ n) u.toNNReal w)) * ∏ i, h i (X (φ n) (r i) w) ∂P (φ n))
        atTop (𝓝 0) := by
      have e : ∀ n, ∫ w, (f (X (φ n) t w) - f (X (φ n) s w) -
          ∫ u in (s : ℝ)..(t : ℝ), G u (X (φ n) u.toNNReal w)) * ∏ i, h i (X (φ n) (r i) w) ∂P (φ n) =
          (∏ i, c i) * ∫ w, (f (X (φ n) t w) - f (X (φ n) s w) -
          ∫ u in (s : ℝ)..(t : ℝ), G u (X (φ n) u.toNNReal w)) * ∏ i, h' i (X (φ n) (r i) w) ∂P (φ n) := by
        intro n
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only
        rw [hprod (fun τ => X (φ n) τ w)]
        ring
      simp_rw [e]
      rw [show (0 : ℝ) = (∏ i, c i) * 0 by ring]
      refine Tendsto.const_mul _ ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n0, hn0⟩ := happ f hf hfc t (ε / 2) (by positivity)
      refine ⟨n0, fun n hn => ?_⟩
      have hφn : n0 ≤ φ n := hn.trans (hφ.id_le n)
      have := hn0 (φ n) hφn s t hst le_rfl k r hr h' hh'n
      rw [Real.dist_eq, sub_zero]
      exact this.trans_lt (by linarith)
    exact tendsto_nhds_unique hlim hzero

end LevyEN

end

open MeasureTheory Filter
open scoped NNReal Topology ContDiff
open EthierKurtz

theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Continuous b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          SolvesLevyTypeMartingaleProblem a b ν μ P X :=
  LevyEN.en_main d a b ν ha hb hbounded hsym hpos hfinite hsetwise μ

