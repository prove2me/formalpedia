-- Prove2me | solution 1 for EthierKurtz.levy_type_approximate_solutions_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:12:36.078834+00:00
-- url     : https://prove2.me/submissions/519b09ed-520d-46d0-bd40-7df6a6bb2bfe

import Mathlib
import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

-- ===== Solutions.RC.C2 =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyRC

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

end LevyRC

end

-- ===== Solutions.RC.Gen =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyRC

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

end LevyRC

end

-- ===== Solutions.RC.Cut =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyRC

variable {d : ℕ}

lemma fderiv_scale_apply (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => u (c • y)) x v = c * fderiv ℝ u (c • x) v := by
  rw [show (fun y => u (c • y)) = (u <| c • ·) from rfl, fderiv_comp_smul (f := u)]; rfl

lemma p2_scale {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 (fun y => u (c • y)) x v w = c ^ 2 * p2 u (c • x) v w := by
  unfold p2
  have e : (fun y => fderiv ℝ (fun y => u (c • y)) y w) =
      fun y => (fun z => c * fderiv ℝ u z w) (c • y) := by
    funext y; exact fderiv_scale_apply u c y w
  rw [e]
  refine (fderiv_scale_apply (fun z => c * fderiv ℝ u z w) c x v).trans ?_
  have hd : Differentiable ℝ (fun z => fderiv ℝ u z w) := fun z =>
    ((diff1_of_c2 hu) z).clm_apply (differentiableAt_const _)
  rw [fderiv_const_mul (hd _)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

/-- the fixed bump: `1` on the unit ball, `0` outside the ball of radius 2 -/
noncomputable def bmp (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- the cutoff at scale `R + 1` -/
noncomputable def chi (R : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bmp d (((R : ℝ) + 1)⁻¹ • x)

lemma cR_pos (R : ℕ) : (0 : ℝ) < ((R : ℝ) + 1)⁻¹ := by positivity

lemma cR_le (R : ℕ) : ((R : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [R.cast_nonneg (α := ℝ)])

lemma chi_cd (R : ℕ) : ContDiff ℝ ∞ (chi (d := d) R) :=
  (bmp d).contDiff.comp (contDiff_const_smul _)

lemma chi_cs (R : ℕ) : HasCompactSupport (chi (d := d) R) :=
  (bmp d).hasCompactSupport.comp_smul (cR_pos R).ne'

lemma chi_nonneg (R : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ chi R x := (bmp d).nonneg

lemma chi_le_one (R : ℕ) (x : EuclideanSpace ℝ (Fin d)) : chi R x ≤ 1 := (bmp d).le_one

lemma chi_one {R : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R + 1) : chi R x = 1 := by
  unfold chi
  refine (bmp d).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (cR_pos R)]
  show ((R : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity)]; linarith

lemma chi_pos {R : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 2 * (R + 1)) : 0 < chi R x := by
  unfold chi
  refine (bmp d).pos_of_mem_ball ?_
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (cR_pos R)]
  show ((R : ℝ) + 1)⁻¹ * ‖x‖ < 2
  rw [inv_mul_lt_iff₀ (by positivity)]; linarith

lemma chi_C2 : ∃ A0 A1 A2, ∀ R : ℕ, C2Bnd (chi (d := d) R) A0 A1 A2 := by
  obtain ⟨A0, A1, A2, h⟩ := C2Bnd_of_cs (bmp d).contDiff (bmp d).hasCompactSupport
  refine ⟨A0, A1, A2, fun R => ⟨(chi_cd R).of_le (by norm_cast), fun x => h.b0 _, fun x => ?_,
    fun x i j => ?_, h.a2⟩⟩
  · have e : fderiv ℝ (chi (d := d) R) x = ((R : ℝ) + 1)⁻¹ • fderiv ℝ (bmp d) (((R : ℝ) + 1)⁻¹ • x) := by
      unfold chi
      rw [show (fun x => (bmp d) (((R : ℝ) + 1)⁻¹ • x)) = ((bmp d) <| ((R : ℝ) + 1)⁻¹ • ·) from rfl,
        fderiv_comp_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (cR_pos R)]
    calc ((R : ℝ) + 1)⁻¹ * ‖fderiv ℝ (bmp d) (((R : ℝ) + 1)⁻¹ • x)‖ ≤ 1 * A1 :=
          mul_le_mul (cR_le R) (h.b1 _) (norm_nonneg _) zero_le_one
      _ = A1 := one_mul _
  · have e : p2 (chi (d := d) R) x (eb i) (eb j) =
        ((R : ℝ) + 1)⁻¹ ^ 2 * p2 (bmp d) (((R : ℝ) + 1)⁻¹ • x) (eb i) (eb j) :=
      p2_scale (h.cd) _ x _ _
    rw [e, abs_mul, abs_of_pos (by have := cR_pos R; positivity)]
    have h1 : ((R : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (cR_pos R).le (cR_le R)
    calc ((R : ℝ) + 1)⁻¹ ^ 2 * |p2 (bmp d) (((R : ℝ) + 1)⁻¹ • x) (eb i) (eb j)| ≤ 1 * A2 :=
          mul_le_mul h1 (h.b2 _ _ _) (abs_nonneg _) zero_le_one
      _ = A2 := one_mul _

lemma chi_tendsto (x : EuclideanSpace ℝ (Fin d)) : Tendsto (fun R : ℕ => chi R x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with R hR
  have : ‖x‖ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
  exact (chi_one (by linarith)).symm

lemma chi_ev_one (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ R : ℕ in atTop, chi (d := d) R =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with R hR
  have : ‖x‖ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  refine chi_one ?_
  have := norm_le_norm_add_norm_sub' y x  -- ‖y‖ ≤ ‖x‖ + ‖y - x‖
  linarith

section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

lemma Lop_chi_bound (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M) :
    ∃ C, ∀ (R : ℕ) z, |Lop a b ν (chi R) z| ≤ C := by
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  obtain ⟨A0, A1, A2, h⟩ := chi_C2 (d := d)
  exact ⟨_, fun R => Lop_bound_C2 (a := a) (b := b) hM hfinite hMν (h R)⟩

lemma Lop_chi_tendsto
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun R : ℕ => Lop a b ν (chi R) z) atTop (𝓝 0) := by
  obtain ⟨t, x⟩ := z
  have hev : ∀ᶠ R : ℕ in atTop, Lop a b ν (chi R) (t, x) =
      ∫ y, (chi R (x + y) - 1) ∂(ν (t, x)) := by
    filter_upwards [chi_ev_one (d := d) x] with R hR
    have h0 : chi R x = 1 := hR.eq_of_nhds
    have h1 : fderiv ℝ (chi (d := d) R) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hR.fderiv (𝕜 := ℝ)] with y hy
      rw [hy, fderiv_const_apply]
    have h1x : fderiv ℝ (chi (d := d) R) x = 0 := h1.eq_of_nhds
    have h2 : ∀ w, fderiv ℝ (fun y => fderiv ℝ (chi (d := d) R) y w) x = 0 := by
      intro w
      have : (fun y => fderiv ℝ (chi (d := d) R) y w) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h1] with y hy; rw [hy]; rfl
      rw [this.fderiv_eq, fderiv_const_apply]
    unfold Lop EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
    dsimp only
    simp only [h2, h1x, h0, zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, zero_div, sub_zero, zero_add]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := ν (t, x)) (l := atTop)
    (F := fun (R : ℕ) y => chi R (x + y) - 1) (f := fun _ => (0 : ℝ))
    (fun y => 2 * wt y)
    (Eventually.of_forall fun R => (((chi_cd R).continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).aestronglyMeasurable) ?_ ((hfinite _).const_mul 2) ?_
  · simpa using hlim
  · filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with R hR
    refine ae_of_all _ fun y => ?_
    have hxR : ‖x‖ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
    rw [Real.norm_eq_abs]
    rcases lt_or_ge ‖y‖ 1 with hy | hy
    · rw [chi_one (by linarith [norm_add_le x y]), sub_self, abs_zero]
      exact mul_nonneg zero_le_two (wt_nonneg y)
    · have h01 := chi_nonneg R (x + y); have h11 := chi_le_one R (x + y)
      have : 1 ≤ 2 * wt y := by
        unfold wt; rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
      rw [abs_le]; constructor <;> linarith
  · refine ae_of_all _ fun y => ?_
    simpa using (chi_tendsto (x + y)).sub_const 1

end

end LevyRC

end

-- ===== Solutions.RC.Base =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace LevyRC

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Path integral of a space-time function along `X` over `[s,t]`. -/
noncomputable def PI (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ u in (s : ℝ)..(t : ℝ), φ (u.toNNReal, X u.toNNReal w)

lemma measurable_eval' {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)

lemma measurable_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω => φ (p.1.toNNReal, X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact hφ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk (hXm.comp h1))

lemma measurable_PI {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) (s t : ℝ≥0) :
    Measurable (PI φ X s t) := by
  have hm := measurable_path hXm hφ
  have hsm : StronglyMeasurable (Function.uncurry
      (fun (u : ℝ) (w : Ω) => φ (u.toNNReal, X u.toNNReal w))) := hm.stronglyMeasurable
  unfold PI
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (s : ℝ) t))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (t : ℝ) s))).measurable)

lemma abs_PI_le (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hb : ∀ z, |φ z| ≤ M) {s t : ℝ≥0} (hst : s ≤ t)
    (w : Ω) : |PI φ X s t w| ≤ M * (t - s) := by
  unfold PI
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
    (C := M) (f := fun u : ℝ => φ (u.toNNReal, X u.toNNReal w)) (fun u hu => by
      rw [Real.norm_eq_abs]; exact hb _)
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))] at h
  exact h

/-- The martingale-problem identity for a single test function `f` with generator `G`. -/
def MPf (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → ∀ (n : ℕ) (r : Fin n → ℝ≥0), (∀ i, r i ≤ s) →
    ∀ h : Fin n → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ w, (f (X t w) - f (X s w) - PI G X s t w) * ∏ i, h i (X (r i) w) ∂P = 0

/-- The natural filtration of a process. -/
def Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : ℝ≥0, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance

lemma Fil_mono (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℝ≥0} (h : s ≤ t) :
    Fil X s ≤ Fil X t :=
  iSup_mono fun _ => iSup_mono' fun hr => ⟨hr.trans h, le_rfl⟩

lemma Fil_le {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : ℝ≥0) : Fil X s ≤ mΩ :=
  iSup_le fun r => iSup_le fun _ => (measurable_eval' hX r).comap_le

lemma comap_le_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s) :
    MeasurableSpace.comap (X r) inferInstance ≤ Fil X s :=
  le_iSup₂ (f := fun r (_ : r ≤ s) => MeasurableSpace.comap (X r) inferInstance) r h

lemma measurableSet_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    MeasurableSet[Fil X s] (X r ⁻¹' A) :=
  comap_le_Fil X h _ ⟨A, hA, rfl⟩

lemma measurable_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s) :
    Measurable[Fil X s] (X r) :=
  fun A hA => measurableSet_Fil X h hA

/-- Increasing continuous approximation of the indicator of an open set. -/
lemma open_approx {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    ∃ g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (U.indicator 1 x)) := by
  have hF : IsClosed Uᶜ := hU.isClosed_compl
  let g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => 1 - (hF.apprSeq n x : ℝ), by fun_prop⟩ 1 (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h1 := HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        have h2 := HasOuterApproxClosed.apprSeq_apply_le_one hF n y
        have h1' : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
        have h2' : ((hF.apprSeq n y : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h2
        have h3 := (hF.apprSeq n x).2
        have h4 := (hF.apprSeq n y).2
        rw [abs_le]; constructor <;> linarith)
  refine ⟨g, fun n x => ?_, fun x => ?_⟩
  · have h1 : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
    have h3 := (hF.apprSeq n x).2
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    constructor <;> linarith
  · have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) x
    have ht' := (NNReal.continuous_coe.tendsto _).comp ht
    have := ht'.const_sub (1 : ℝ)
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    have heq : U.indicator 1 x = 1 - ((Uᶜ.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) := by
      by_cases hx : x ∈ U <;> simp [hx, Set.indicator]
    rw [heq]
    exact this

/-- Cylinder sets of the natural filtration (open sets at finitely many times `≤ s`). -/
def cyl (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : Set (Set Ω) :=
  {A | ∃ (n : ℕ) (r : Fin n → ℝ≥0) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, r i ≤ s) ∧ (∀ i, IsOpen (U i)) ∧ A = {w | ∀ i, X (r i) w ∈ U i}}

lemma isPiSystem_cyl (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    IsPiSystem (cyl X s) := by
  rintro A ⟨n, r, U, hr, hU, rfl⟩ B ⟨m, r', U', hr', hU', rfl⟩ -
  refine ⟨n + m, Fin.append r r', Fin.append U U', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hr, hr']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hU, hU']
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [h1, h2]
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd m i),
        fun i => by simpa using h (Fin.natAdd n i)⟩

lemma Fil_eq_generateFrom (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    Fil X s = MeasurableSpace.generateFrom (cyl X s) := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin d)), borel,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨1, fun _ => r, fun _ => U, fun _ => hr, fun _ => hU, ?_⟩
    ext w; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, r, U, hr, hU, rfl⟩
    have : {w | ∀ i, X (r i) w ∈ U i} = ⋂ i, X (r i) ⁻¹' U i := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Fil X (hr i) (hU i).measurableSet

section mp

variable {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ}

/-- the increment of the MP functional -/
noncomputable def mpInc (f : EuclideanSpace ℝ (Fin d) → ℝ) (G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) (w : Ω) : ℝ :=
  f (X t w) - f (X s w) - PI G X s t w

lemma measurable_mpInc (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) (s t : ℝ≥0) : Measurable (mpInc f G X s t) :=
  ((hf.measurable.comp (measurable_eval' hX t)).sub (hf.measurable.comp (measurable_eval' hX s))).sub
    (measurable_PI hX hG s t)

lemma abs_mpInc_le {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C) {s t : ℝ≥0} (hst : s ≤ t)
    (w : Ω) : |mpInc f G X s t w| ≤ B + B + C * (t - s) := by
  have h1 := abs_PI_le G X hGC hst w
  unfold mpInc
  have := abs_sub (f (X t w) - f (X s w)) (PI G X s t w)
  have := abs_sub (f (X t w)) (f (X s w))
  linarith [hfB (X t w), hfB (X s w)]

lemma integrable_mpInc (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C) {s t : ℝ≥0}
    (hst : s ≤ t) : Integrable (mpInc f G X s t) P :=
  Integrable.of_bound (measurable_mpInc hX hf hG s t).aestronglyMeasurable _
    (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ abs_mpInc_le hfB hGC hst w)

lemma hist_cyl (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C)
    (hmp : MPf P X f G) {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (hU : ∀ i, IsOpen (U i)) :
    ∫ w, mpInc f G X s t w * ∏ i, (U i).indicator 1 (X (r i) w) ∂P = 0 := by
  choose g hg01 hgt using fun i => open_approx (hU i)
  set K := B + B + C * (t - s)
  have hC := fun w => abs_mpInc_le (X := X) hfB hGC hst w
  have hmp' := measurable_mpInc hX hf hG s t
  have hk : ∀ k : ℕ, ∫ w, mpInc f G X s t w * ∏ i, g i k (X (r i) w) ∂P = 0 := fun k =>
    hmp s t hst n r hr (fun i => g i k)
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k w => mpInc f G X s t w * ∏ i, g i k (X (r i) w))
    (f := fun w => mpInc f G X s t w * ∏ i, (U i).indicator 1 (X (r i) w))
    (fun _ => K) (fun k => ?_) (integrable_const K) (fun k => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_)
  · simp only [hk] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)
  · exact (hmp'.mul (Finset.measurable_prod _ fun i _ =>
      (g i k).continuous.measurable.comp (measurable_eval' hX (r i)))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs]
    have : ‖∏ i, g i k (X (r i) w)‖ ≤ 1 := by
      rw [norm_prod]
      apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
      intro i _
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 i k _).1]; exact (hg01 i k _).2
    calc |mpInc f G X s t w| * ‖∏ i, g i k (X (r i) w)‖ ≤ K * 1 :=
          mul_le_mul (hC w) this (norm_nonneg _) ((abs_nonneg _).trans (hC w))
      _ = K := mul_one K
  · exact (tendsto_finsetProd _ fun i _ => hgt i (X (r i) w)).const_mul _

/-- Set-integral form of the martingale identity on the natural filtration. -/
lemma setIntegral_mpInc (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C)
    (hmp : MPf P X f G) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ A, MeasurableSet[Fil X s] A → ∫ w in A, mpInc f G X s t w ∂P = 0 := by
  have hint : Integrable (mpInc f G X s t) P := integrable_mpInc hX hf hG hfB hGC hst
  have hle := Fil_le hX s
  have htot : ∫ w, mpInc f G X s t w ∂P = 0 := by
    have := hist_cyl hX hf hG hfB hGC hmp hst (n := 0) Fin.elim0 (fun i => i.elim0)
      Fin.elim0 (fun i => i.elim0)
    simpa using this
  intro A hA
  refine MeasurableSpace.induction_on_inter (C := fun A _ => ∫ w in A, mpInc f G X s t w ∂P = 0)
    (Fil_eq_generateFrom X s) (isPiSystem_cyl X s) (by simp) ?_ ?_ ?_ A hA
  · rintro _ ⟨n, r, U, hr, hU, rfl⟩
    rw [← integral_indicator (hle _ ((Fil_eq_generateFrom X s) ▸
      MeasurableSpace.measurableSet_generateFrom ⟨n, r, U, hr, hU, rfl⟩))]
    rw [← hist_cyl hX hf hG hfB hGC hmp hst r hr U hU]
    congr 1; funext w
    by_cases hw : ∀ i, X (r i) w ∈ U i
    · rw [Set.indicator_of_mem (by exact hw), Finset.prod_eq_one (fun i _ => by
        simp [Set.indicator_of_mem (hw i)]), mul_one]
    · rw [Set.indicator_of_notMem (by exact hw)]
      push_neg at hw
      obtain ⟨i, hi⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi]),
        mul_zero]
  · intro B hB hB0
    rw [setIntegral_compl (hle _ hB) hint, htot, hB0, sub_zero]
  · intro F hdisj hFm hF0
    rw [integral_iUnion (fun i => hle _ (hFm i)) hdisj hint.integrableOn]
    simp [hF0]

end mp

end LevyRC

end

-- ===== Solutions.ENA.Basic =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace LevyENA
open LevyRC

variable {d : ℕ}

/-- cutoff at radius `r`: `1` on `B_r`, `0` off `B_{2r}` -/
noncomputable def cut (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := bmp d (r⁻¹ • x)

lemma cut_cd (r : ℝ) : ContDiff ℝ ∞ (cut (d := d) r) := (bmp d).contDiff.comp (contDiff_const_smul _)

lemma cut_cs {r : ℝ} (hr : 0 < r) : HasCompactSupport (cut (d := d) r) :=
  (bmp d).hasCompactSupport.comp_smul (inv_pos.2 hr).ne'

lemma cut_nonneg (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cut r x := (bmp d).nonneg

lemma cut_le_one (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : cut r x ≤ 1 := (bmp d).le_one

lemma cut_one {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ r) : cut r x = 1 := by
  unfold cut
  refine (bmp d).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  show r⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hr]; linarith

lemma cut_zero {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * r ≤ ‖x‖) : cut r x = 0 := by
  unfold cut
  refine (bmp d).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  show (2 : ℝ) ≤ r⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hr]; linarith

lemma cut_C2 : ∃ A0 A1 A2 : ℝ, 0 ≤ A1 ∧ 0 ≤ A2 ∧
    ∀ r : ℝ, 1 ≤ r → C2Bnd (cut (d := d) r) A0 (r⁻¹ * A1) (r⁻¹ * A2) := by
  obtain ⟨A0, A1, A2, h⟩ := C2Bnd_of_cs (bmp d).contDiff (bmp d).hasCompactSupport
  refine ⟨A0, A1, A2, h.A1_nonneg, h.a2, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hc : 0 < r⁻¹ := inv_pos.2 hr0
  have hc1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  refine ⟨(cut_cd r).of_le (by norm_cast), fun x => h.b0 _, fun x => ?_, fun x i j => ?_,
    mul_nonneg hc.le h.a2⟩
  · have e : fderiv ℝ (cut (d := d) r) x = r⁻¹ • fderiv ℝ (bmp d) (r⁻¹ • x) := by
      unfold cut
      rw [show (fun x => (bmp d) (r⁻¹ • x)) = ((bmp d) <| r⁻¹ • ·) from rfl, fderiv_comp_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (h.b1 _) hc.le
  · have e : p2 (cut (d := d) r) x (eb i) (eb j) = r⁻¹ ^ 2 * p2 (bmp d) (r⁻¹ • x) (eb i) (eb j) :=
      p2_scale (h.cd) _ x _ _
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have h1 : r⁻¹ ^ 2 ≤ r⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_left hc.le hc1
    exact mul_le_mul h1 (h.b2 _ _ _) (abs_nonneg _) hc.le

/-- the Lévy weight is at least `1/2` off the unit ball -/
lemma half_le_wt {y : EuclideanSpace ℝ (Fin d)} (hy : 1 < ‖y‖) : 1 / 2 ≤ wt y := by
  unfold wt
  have hd : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hd]; nlinarith

/-- mass of the big jumps is controlled by the weighted mass -/
lemma nu_le_two_int {m : Measure (EuclideanSpace ℝ (Fin d))} (hm : Integrable (fun y => wt y) m)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS1 : S ⊆ {y | 1 < ‖y‖}) :
    m S ≠ ⊤ ∧ m.real S ≤ 2 * ∫ y in S, wt y ∂m := by
  have h1 : (1 / 2 : ℝ≥0∞) * m S ≤ ENNReal.ofReal (∫ y in S, wt y ∂m) := by
    rw [ofReal_integral_eq_lintegral_ofReal hm.integrableOn (ae_of_all _ fun y => wt_nonneg y)]
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hS fun y hy => ?_
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp]
    exact ENNReal.ofReal_le_ofReal (half_le_wt (hS1 hy))
  have hfin : m S ≠ ⊤ := by
    intro htop
    rw [htop] at h1
    simp at h1
  refine ⟨hfin, ?_⟩
  have h2 : m S ≤ 2 * ENNReal.ofReal (∫ y in S, wt y ∂m) := by
    calc m S = 2 * ((1 / 2 : ℝ≥0∞) * m S) := by
          rw [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2) = 1 by
            rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_mul]
      _ ≤ _ := by gcongr
  have hI : 0 ≤ ∫ y in S, wt y ∂m := setIntegral_nonneg hS fun y _ => wt_nonneg y
  calc m.real S = (m S).toReal := rfl
    _ ≤ (2 * ENNReal.ofReal (∫ y in S, wt y ∂m)).toReal :=
        ENNReal.toReal_mono (by finiteness) h2
    _ = 2 * ∫ y in S, wt y ∂m := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hI]; simp

/-- the big-jump exit set -/
def Sx (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | 1 < ‖y‖ ∧ r < ‖x + y‖}

lemma measurableSet_Sx (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : MeasurableSet (Sx r x) := by
  unfold Sx
  exact (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_const (measurable_norm.comp (measurable_const.add measurable_id)))

lemma Sx_sub (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Sx r x ⊆ {y | 1 < ‖y‖} := fun y hy => hy.1

/-- pointwise lower bound for the jump integrand of a cutoff -/
lemma jint_lower {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd u A0 A1 A2)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) {r : ℝ} (hr : 0 < r)
    (hone : ∀ x, ‖x‖ ≤ r → u x = 1) (hzero : ∀ x, 2 * r ≤ ‖x‖ → u x = 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    -((3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * wt y) -
        (if ‖x‖ < 2 * r then 1 else 0) * (Sx r x).indicator 1 y ≤ jint u x y := by
  have hA1 := h.A1_nonneg; have hA2 := h.A2'_nonneg
  have hd : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hDy : |fderiv ℝ u x y| ≤ A1 * ‖y‖ := by
    rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.b1 x) (norm_nonneg _))
  have hw0 := wt_nonneg y
  unfold jint
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · have hS : (Sx r x).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 :=
      Set.indicator_of_notMem (fun hy => by have := hy.1; linarith) _
    rw [hS, mul_zero, sub_zero]
    have e : u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2) =
        (u (x + y) - u x - fderiv ℝ u x y) + fderiv ℝ u x y * wt y := by
      unfold wt; field_simp; ring
    rw [e]
    have t1 := h.taylor x y
    have hw : ‖y‖ ^ 2 ≤ 2 * wt y := by
      unfold wt
      have hr2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      rw [mul_div_assoc', le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖y‖)]
    have t2 : |fderiv ℝ u x y * wt y| ≤ A1 * wt y := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right (hDy.trans (by nlinarith [norm_nonneg y])) hw0
    have t1' : |u (x + y) - u x - fderiv ℝ u x y| ≤ (d : ℝ) ^ 2 * A2 * (2 * wt y) :=
      t1.trans (mul_le_mul_of_nonneg_left hw hA2)
    have := neg_abs_le (u (x + y) - u x - fderiv ℝ u x y)
    have := neg_abs_le (fderiv ℝ u x y * wt y)
    nlinarith
  · have hw := half_le_wt h1
    have t3 : |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤ A1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      nlinarith [sq_nonneg (‖y‖ - 1)]
    have t4 : u x - u (x + y) ≤ (if ‖x‖ < 2 * r then 1 else 0) * (Sx r x).indicator 1 y := by
      by_cases hx : ‖x‖ < 2 * r
      · rw [if_pos hx, one_mul]
        by_cases hxy : r < ‖x + y‖
        · rw [Set.indicator_of_mem (show y ∈ Sx r x from ⟨h1, hxy⟩)]
          simp only [Pi.one_apply]; linarith [(h01 x).2, (h01 (x + y)).1]
        · rw [hone (x + y) (not_lt.1 hxy)]; linarith [(h01 x).2, (h01 x).1,
            show 0 ≤ (Sx r x).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y from
              Set.indicator_nonneg (fun _ _ => zero_le_one) _]
      · rw [if_neg hx, zero_mul, hzero x (not_lt.1 hx)]; linarith [(h01 (x + y)).1]
    have := neg_abs_le (fderiv ℝ u x y / (1 + ‖y‖ ^ 2))
    have h5 : A1 ≤ (3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * wt y := by nlinarith
    set I := (if ‖x‖ < 2 * r then (1 : ℝ) else 0) * (Sx r x).indicator 1 y with hI
    set D := fderiv ℝ u x y / (1 + ‖y‖ ^ 2) with hD
    set K := (3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * wt y with hK
    have h6 : D ≤ |D| := le_abs_self D
    linarith

end LevyENA

end

-- ===== Solutions.ENA.Lower =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace LevyENA
open LevyRC

variable {d : ℕ}

section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

lemma integrable_jint (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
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

lemma Lop_lower {M Mν : ℝ} (hM : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hMν : ∀ z, ∫ y, wt y ∂(ν z) ≤ Mν)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd u A0 A1 A2)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) {r : ℝ} (hr : 0 < r)
    (hone : ∀ x, ‖x‖ ≤ r → u x = 1) (hzero : ∀ x, 2 * r ≤ ‖x‖ → u x = 0)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    -((1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) + A1 * M +
        (3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Mν) -
      (if ‖z.2‖ < 2 * r then 1 else 0) * (ν z).real (Sx r z.2) ≤ Lop a b ν u z := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  have hA1 := h.A1_nonneg
  have hA2 := h.a2
  set Kj := 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2) with hKj
  have hKj0 : 0 ≤ Kj := by positivity
  set c : ℝ := if ‖z.2‖ < 2 * r then 1 else 0 with hc
  have hwi : Integrable (fun y => wt y) (ν z) := by
    have := hfinite z; unfold wt; exact this
  obtain ⟨hfin, -⟩ := nu_le_two_int hwi (measurableSet_Sx r z.2) (Sx_sub r z.2)
  have hind : Integrable ((Sx r z.2).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) (ν z) :=
    (integrable_indicator_iff (measurableSet_Sx r z.2)).2 (integrableOn_const hfin)
  have hjump : -(Kj * Mν) - c * (ν z).real (Sx r z.2) ≤
      ∫ y, (u (z.2 + y) - u z.2 - fderiv ℝ u z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2)) := by
    have hlow : Integrable (fun y => -(Kj * wt y) - c * (Sx r z.2).indicator 1 y) (ν z) :=
      (hwi.const_mul Kj).neg.sub (hind.const_mul c)
    have hmono := integral_mono hlow (integrable_jint hfinite h z z.2)
      (fun y => jint_lower h h01 hr hone hzero z.2 y)
    have hL : ∫ y, (-(Kj * wt y) - c * (Sx r z.2).indicator 1 y) ∂(ν z) =
        -(Kj * ∫ y, wt y ∂(ν z)) - c * (ν z).real (Sx r z.2) := by
      rw [integral_sub (f := fun y => -(Kj * wt y)) (g := fun y => c * (Sx r z.2).indicator 1 y)
        (by exact (hwi.const_mul Kj).neg) (hind.const_mul c), integral_neg, integral_const_mul,
        integral_const_mul, integral_indicator_one (measurableSet_Sx r z.2)]
    rw [hL] at hmono
    have hI : ∫ y, wt y ∂(ν z) ≤ Mν := hMν z
    have : -(Kj * Mν) ≤ -(Kj * ∫ y, wt y ∂(ν z)) := by
      have := mul_le_mul_of_nonneg_left hI hKj0; linarith
    refine le_trans ?_ hmono
    linarith
  have hdiff : |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
      ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((coord_le _ i j).trans (hM _).1) (h.b2 z.2 i j) (abs_nonneg _) hM0
  have hdrift : |fderiv ℝ u z.2 (b (z.1, z.2))| ≤ A1 * M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u z.2).le_opNorm _).trans (mul_le_mul (h.b1 _) (hM _).2 (norm_nonneg _) hA1)
  unfold Lop EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
  have e1 := neg_abs_le ((1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1)))
  have e2 := neg_abs_le (fderiv ℝ u z.2 (b (z.1, z.2)))
  have e3 : -((Kj) * Mν) = -(Kj * Mν) := rfl
  linarith

end

end LevyENA

end

-- ===== Solutions.ENA.Tail =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace LevyENA
open LevyRC

variable {d : ℕ}

lemma measurableSet_gt_norm (c : ℝ) : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | c < ‖y‖} :=
  measurableSet_lt measurable_const measurable_norm

lemma iInter_gt_norm : (⋂ n : ℕ, {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) + 1 < ‖y‖}) = ∅ := by
  ext y
  simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
  refine ⟨⌈‖y‖⌉₊, ?_⟩
  have := Nat.le_ceil ‖y‖
  linarith

lemma antitone_gt_norm : Antitone (fun n : ℕ => {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) + 1 < ‖y‖}) := by
  intro n m hnm y hy
  simp only [mem_setOf_eq] at hy ⊢
  have : (n : ℝ) ≤ m := by exact_mod_cast hnm
  linarith

/-- Dini: the jump tails are uniformly small on compact space-time sets -/
lemma tail_unif {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (T : ℝ≥0) (R η : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → ‖z.2‖ ≤ R →
      ∫ y in {y | ρ < ‖y‖}, wt y ∂(ν z) ≤ η := by
  set F : ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun n z => ∫ y in {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) + 1 < ‖y‖}, wt y ∂(ν z) with hF
  have hcont : ∀ n, Continuous (F n) := fun n => (hsetwise _ (measurableSet_gt_norm _)).1
  have hwi : ∀ z, Integrable (fun y => wt y) (ν z) := fun z => hfinite z
  have hanti : ∀ z, Antitone (fun n => F n z) := by
    intro z n m hnm
    exact setIntegral_mono_set (hwi z).integrableOn (ae_of_all _ fun y => wt_nonneg y)
      (antitone_gt_norm hnm).eventuallyLE
  have htend : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0) := by
    intro z
    have := tendsto_setIntegral_of_antitone (μ := ν z) (f := fun y => wt y) (ι := ℕ)
      (s := fun n : ℕ => {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) + 1 < ‖y‖})
      (fun n => measurableSet_gt_norm (d := d) ((n : ℝ) + 1)) antitone_gt_norm ⟨0, (hwi z).integrableOn⟩
    rw [iInter_gt_norm, Measure.restrict_empty, integral_zero_measure] at this
    exact this
  set U : ℕ → Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := fun n => {z | F n z < η} with hU
  have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_lt (hcont n) continuous_const
  have hK : IsCompact (Icc (0 : ℝ≥0) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcov : Icc (0 : ℝ≥0) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ ⋃ n, U n := by
    intro z _
    obtain ⟨n, hn⟩ := ((htend z).eventually (gt_mem_nhds hη)).exists
    exact mem_iUnion.2 ⟨n, hn⟩
  have hdir : Directed (· ⊆ ·) U :=
    Monotone.directed_le (fun n m hnm z hz => lt_of_le_of_lt (hanti z hnm) hz)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U hUo hcov hdir
  refine ⟨(n : ℝ) + 1, by linarith [n.cast_nonneg (α := ℝ)], fun z hz1 hz2 => ?_⟩
  have hz : z ∈ Icc (0 : ℝ≥0) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    ⟨⟨bot_le, hz1⟩, by simpa using hz2⟩
  exact (hn hz).le

/-- tails of the initial law -/
lemma mu_tail (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (η : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 1 ≤ r ∧ μ.real {x | r < ‖x‖} ≤ η := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (ι := ℕ)
    (s := fun n : ℕ => {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) + 1 < ‖y‖})
    (fun n => (measurableSet_gt_norm (d := d) ((n : ℝ) + 1)).nullMeasurableSet) antitone_gt_norm
    ⟨0, measure_ne_top _ _⟩
  rw [iInter_gt_norm, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  refine ⟨(n : ℝ) + 1, by linarith [n.cast_nonneg (α := ℝ)], ?_⟩
  have : μ {x : EuclideanSpace ℝ (Fin d) | (n : ℝ) + 1 < ‖x‖} ≤ ENNReal.ofReal η := hn.le
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hη.le this

/-- recursive choice of radii -/
lemma exists_radii (ρf : ℝ → ℕ → ℝ) (rμ : ℕ → ℝ) :
    ∃ r : ℕ → ℝ, (∀ k, (2 : ℝ) ^ k ≤ r k) ∧ (∀ k, rμ k ≤ r k) ∧
      (∀ k, 2 * r k + ρf (2 * r k) k ≤ r (k + 1)) := by
  let r : ℕ → ℝ := fun n => Nat.rec (motive := fun _ => ℝ) (max (rμ 0) 1)
    (fun k rk => max (max (2 * rk + ρf (2 * rk) k) (rμ (k + 1))) (2 ^ (k + 1))) n
  have h0 : r 0 = max (rμ 0) 1 := rfl
  have hs : ∀ k, r (k + 1) = max (max (2 * r k + ρf (2 * r k) k) (rμ (k + 1))) (2 ^ (k + 1)) :=
    fun k => rfl
  refine ⟨r, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · cases k with
    | zero => rw [h0]; simp
    | succ k => rw [hs]; exact le_max_right _ _
  · cases k with
    | zero => rw [h0]; exact le_max_left _ _
    | succ k => rw [hs]; exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [hs]; exact (le_max_left _ _).trans (le_max_left _ _)

end LevyENA

end

-- ===== Solutions.ENA.MP =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyENA
open LevyRC

variable {d : ℕ}

section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {μ : Measure (EuclideanSpace ℝ (Fin d))}

lemma integrable_PI (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hGm : Measurable G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) : Integrable (PI G X s t) P :=
  Integrable.of_bound (measurable_PI hXm hGm s t).aestronglyMeasurable (C * (t - s))
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact abs_PI_le G X hGb hst w)

lemma abs_prod_bcf_le {n : ℕ} (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : |∏ i, h i (x i)| ≤ ∏ i, ‖h i‖ := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
    rw [← Real.norm_eq_abs]; exact (h i).norm_coe_le_norm _

/-- the martingale identity, split into its two expectations -/
lemma mp_split (hX : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hLm : Measurable (Lop a b ν f)) {C : ℝ} (hLb : ∀ z, |Lop a b ν f z| ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (f (X t w) - f (X s w)) * ∏ i, h i (X (r i) w) ∂P =
      ∫ w, PI (Lop a b ν f) X s t w * ∏ i, h i (X (r i) w) ∂P := by
  have hXm := hX.1
  have h0 := hX.2.2 f hf hfc s t hst n r hr h
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hPm : Measurable (fun w => ∏ i, h i (X (r i) w)) :=
    Finset.measurable_fun_prod _ fun i _ => (h i).continuous.measurable.comp (measurable_eval' hXm (r i))
  have hPb : ∀ w, |∏ i, h i (X (r i) w)| ≤ ∏ i, ‖h i‖ := fun w => abs_prod_bcf_le h _
  have hfm : Measurable (fun w => f (X t w) - f (X s w)) :=
    (hf.continuous.measurable.comp (measurable_eval' hXm t)).sub
      (hf.continuous.measurable.comp (measurable_eval' hXm s))
  have i1 : Integrable (fun w => (f (X t w) - f (X s w)) * ∏ i, h i (X (r i) w)) P := by
    refine Integrable.of_bound (hfm.mul hPm).aestronglyMeasurable ((B + B) * ∏ i, ‖h i‖)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have e1 : |f (X t w) - f (X s w)| ≤ B + B := by
      have := abs_sub (f (X t w)) (f (X s w))
      have h1 := hB (X t w); have h2 := hB (X s w)
      rw [Real.norm_eq_abs] at h1 h2; linarith
    exact mul_le_mul e1 (hPb w) (abs_nonneg _) ((abs_nonneg _).trans e1)
  have i2 : Integrable (fun w => PI (Lop a b ν f) X s t w * ∏ i, h i (X (r i) w)) P := by
    refine Integrable.of_bound ((measurable_PI hXm hLm s t).mul hPm).aestronglyMeasurable
      ((C * (t - s)) * ∏ i, ‖h i‖) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have e1 := abs_PI_le (Lop a b ν f) X hLb hst w
    exact mul_le_mul e1 (hPb w) (abs_nonneg _) ((abs_nonneg _).trans e1)
  refine sub_eq_zero.1 ?_
  rw [← integral_sub i1 i2]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) h0
  simp only [PI, Lop]
  ring

/-- the martingale identity without history -/
lemma mp_expect (hX : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hLm : Measurable (Lop a b ν f)) {C : ℝ} (hLb : ∀ z, |Lop a b ν f z| ≤ C)
    (t : ℝ≥0) :
    ∫ w, f (X t w) ∂P - ∫ w, f (X 0 w) ∂P = ∫ w, PI (Lop a b ν f) X 0 t w ∂P := by
  have h := mp_split hX hf hfc hLm hLb (bot_le : (0:ℝ≥0) ≤ t) (n := 0) Fin.elim0 (fun i => i.elim0) Fin.elim0
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hXm := hX.1
  have it : ∀ τ, Integrable (fun w => f (X τ w)) P := fun τ =>
    Integrable.of_bound (hf.continuous.measurable.comp (measurable_eval' hXm τ)).aestronglyMeasurable B
      (ae_of_all _ fun w => hB _)
  rw [← integral_sub (it t) (it 0)]
  exact h


/-- the approximate martingale identity, split into its two expectations -/
lemma mp_split_approx (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hLm : Measurable (Lop a b ν f)) {C : ℝ} (hLb : ∀ z, |Lop a b ν f z| ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) {ε : ℝ}
    (happ : |∫ w, (f (X t w) - f (X s w) - ∫ u in (s : ℝ)..(t : ℝ),
      EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X u.toNNReal w)) * ∏ i, h i (X (r i) w) ∂P| ≤ ε) :
    |∫ w, (f (X t w) - f (X s w)) * ∏ i, h i (X (r i) w) ∂P -
      ∫ w, PI (Lop a b ν f) X s t w * ∏ i, h i (X (r i) w) ∂P| ≤ ε := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hPm : Measurable (fun w => ∏ i, h i (X (r i) w)) :=
    Finset.measurable_fun_prod _ fun i _ => (h i).continuous.measurable.comp (measurable_eval' hXm (r i))
  have hPb : ∀ w, |∏ i, h i (X (r i) w)| ≤ ∏ i, ‖h i‖ := fun w => abs_prod_bcf_le h _
  have hfm : Measurable (fun w => f (X t w) - f (X s w)) :=
    (hf.continuous.measurable.comp (measurable_eval' hXm t)).sub
      (hf.continuous.measurable.comp (measurable_eval' hXm s))
  have i1 : Integrable (fun w => (f (X t w) - f (X s w)) * ∏ i, h i (X (r i) w)) P := by
    refine Integrable.of_bound (hfm.mul hPm).aestronglyMeasurable ((B + B) * ∏ i, ‖h i‖)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have e1 : |f (X t w) - f (X s w)| ≤ B + B := by
      have := abs_sub (f (X t w)) (f (X s w))
      have h1 := hB (X t w); have h2 := hB (X s w)
      rw [Real.norm_eq_abs] at h1 h2; linarith
    exact mul_le_mul e1 (hPb w) (abs_nonneg _) ((abs_nonneg _).trans e1)
  have i2 : Integrable (fun w => PI (Lop a b ν f) X s t w * ∏ i, h i (X (r i) w)) P := by
    refine Integrable.of_bound ((measurable_PI hXm hLm s t).mul hPm).aestronglyMeasurable
      ((C * (t - s)) * ∏ i, ‖h i‖) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have e1 := abs_PI_le (Lop a b ν f) X hLb hst w
    exact mul_le_mul e1 (hPb w) (abs_nonneg _) ((abs_nonneg _).trans e1)
  rw [← integral_sub i1 i2]
  refine le_trans (le_of_eq ?_) happ
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [PI, Lop]
  ring

/-- the approximate martingale identity without history -/
lemma mp_expect_approx (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hLm : Measurable (Lop a b ν f)) {C : ℝ} (hLb : ∀ z, |Lop a b ν f z| ≤ C)
    (t : ℝ≥0) {ε : ℝ}
    (happ : |∫ w, (f (X t w) - f (X 0 w) - ∫ u in ((0 : ℝ≥0) : ℝ)..(t : ℝ),
      EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X u.toNNReal w)) *
        ∏ i : Fin 0, (Fin.elim0 i : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (X ((Fin.elim0 i : ℝ≥0)) w) ∂P| ≤ ε) :
    |∫ w, f (X t w) ∂P - ∫ w, f (X 0 w) ∂P - ∫ w, PI (Lop a b ν f) X 0 t w ∂P| ≤ ε := by
  have h := mp_split_approx (a := a) (b := b) (ν := ν) hXm hf hfc hLm hLb (bot_le : (0:ℝ≥0) ≤ t)
    (n := 0) Fin.elim0 Fin.elim0 happ
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have it : ∀ τ, Integrable (fun w => f (X τ w)) P := fun τ =>
    Integrable.of_bound (hf.continuous.measurable.comp (measurable_eval' hXm τ)).aestronglyMeasurable B
      (ae_of_all _ fun w => hB _)
  rw [← integral_sub (it t) (it 0)]
  exact h

end

end LevyENA

end

-- ===== Solutions.ENA.Part1 =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyENA
open LevyRC

variable {d : ℕ}

/-- shell indicators: `sh (k+1) x = 1` iff `‖x‖ < 2 r_k` -/
noncomputable def sh (r : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => 0
  | (k + 1) => if ‖x‖ < 2 * r k then 1 else 0

lemma sh_le_one (r : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ∀ k, sh r x k ≤ 1
  | 0 => by simp [sh]
  | (k + 1) => by simp only [sh]; split_ifs <;> norm_num

lemma sum_sh (r : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    ∑ k ∈ Finset.range K, (sh r x (k + 1) - sh r x k) ≤ 1 := by
  rw [Finset.sum_range_sub (fun j => sh r x j) K]
  simp only [sh, sub_zero]
  exact sh_le_one r x K

lemma intervalIntegrable_path {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hGm : Measurable G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C)
    (w : Ω) (s t : ℝ) : IntervalIntegrable (fun u : ℝ => G (u.toNNReal, X u.toNNReal w)) volume s t := by
  have hm : Measurable (fun u : ℝ => G (u.toNNReal, X u.toNNReal w)) :=
    (measurable_path hXm hGm).comp (measurable_id.prodMk measurable_const)
  refine (Measure.integrableOn_of_bounded (M := C) (isCompact_uIcc.measure_lt_top).ne
    hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)).intervalIntegrable
  rw [Real.norm_eq_abs]; exact hGb _

section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

/-- per-shell bound on the big-jump exit mass -/
lemma e_bound (hwi : ∀ z, Integrable (fun y => wt y) (ν z)) {Mν : ℝ}
    (hMν : ∀ z, ∫ y, wt y ∂(ν z) ≤ Mν) {T : ℝ≥0} (r ρ : ℕ → ℝ) (hρ1 : ∀ k, 1 ≤ ρ k)
    (hmono : Monotone r) (hgap : ∀ k, 2 * r k + ρ k ≤ r (k + 1))
    (htail : ∀ k (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)), z.1 ≤ T → ‖z.2‖ ≤ 2 * r k →
      ∫ y in {y | ρ k < ‖y‖}, wt y ∂(ν z) ≤ (1 / 2) ^ (k + 1))
    (k : ℕ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) (hz : z.1 ≤ T) :
    (if ‖z.2‖ < 2 * r k then 1 else 0) * (ν z).real (Sx (r k) z.2) ≤
      2 * Mν * (sh r z.2 (k + 1) - sh r z.2 k) + 2 * (1 / 2) ^ k := by
  have hbig : ∀ R, (ν z).real (Sx R z.2) ≤ 2 * Mν := fun R => by
    obtain ⟨-, h⟩ := nu_le_two_int (hwi z) (measurableSet_Sx R z.2) (Sx_sub R z.2)
    have h2 := setIntegral_le_integral (s := Sx R z.2) (hwi z) (ae_of_all _ fun y => wt_nonneg y)
    linarith [hMν z]
  have hp : ∀ j : ℕ, (0 : ℝ) ≤ (1 / 2) ^ j := fun j => by positivity
  by_cases hx : ‖z.2‖ < 2 * r k
  · rw [if_pos hx, one_mul]
    have hs1 : sh r z.2 (k + 1) = 1 := by simp [sh, hx]
    rw [hs1]
    cases k with
    | zero =>
      simp only [sh, sub_zero, mul_one]
      linarith [hbig (r 0), hp 0]
    | succ k =>
      by_cases hx' : ‖z.2‖ < 2 * r k
      · have hs0 : sh r z.2 (k + 1) = 1 := by simp [sh, hx']
        rw [hs0, sub_self, mul_zero, zero_add]
        have hsub : Sx (r (k + 1)) z.2 ⊆ {y | ρ k < ‖y‖} := by
          intro y hy
          have h1 : r (k + 1) < ‖z.2 + y‖ := hy.2
          have h2 := norm_add_le z.2 y
          have h3 := hgap k
          show ρ k < ‖y‖
          linarith
        have hsub1 : {y : EuclideanSpace ℝ (Fin d) | ρ k < ‖y‖} ⊆ {y | 1 < ‖y‖} := fun y hy =>
          lt_of_le_of_lt (hρ1 k) hy
        obtain ⟨hfin, hle⟩ := nu_le_two_int (hwi z) (measurableSet_gt_norm (ρ k)) hsub1
        have ht := htail k z hz hx'.le
        calc (ν z).real (Sx (r (k + 1)) z.2) ≤ (ν z).real {y | ρ k < ‖y‖} := measureReal_mono hsub hfin
          _ ≤ 2 * (1 / 2) ^ (k + 1) := by linarith
      · have hs0 : sh r z.2 (k + 1) = 0 := by simp [sh, hx']
        rw [hs0, sub_zero, mul_one]
        linarith [hbig (r (k + 1)), hp (k + 1)]
  · rw [if_neg hx, zero_mul]
    have hs1 : sh r z.2 (k + 1) = 0 := by simp [sh, hx]
    have hs0 : sh r z.2 k = 0 := by
      cases k with
      | zero => rfl
      | succ k =>
        have : ¬ ‖z.2‖ < 2 * r k := fun h => hx (lt_of_lt_of_le h (by linarith [hmono (Nat.le_succ k)]))
        simp [sh, this]
    rw [hs1, hs0, sub_self, mul_zero, zero_add]
    linarith [hp k]

end

end LevyENA

end

-- ===== Solutions.ENA.Main1A =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyENA
open LevyRC

/-- **Compact containment**, uniformly over drifts and solutions. -/
theorem part1A (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (M : ℝ) (hM : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) (ha : Measurable a) (hb : Measurable b)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ)
    (htight1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε)
    (happrox : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
        ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
          ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
            |∫ w, (f (X n t w) - f (X n s w) -
                ∫ u in (s : ℝ)..(t : ℝ),
                  EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) :
    ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ n, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε := by
  intro T ε hε
  obtain ⟨-, Mν, hMν0⟩ := hsetwise Set.univ MeasurableSet.univ
  have hwi : ∀ z, Integrable (fun y => wt y) (ν z) := fun z => hfinite z
  have hMν : ∀ z, ∫ y, wt y ∂(ν z) ≤ Mν := fun z => by
    have := hMν0 z; rw [setIntegral_univ] at this; exact (le_abs_self _).trans this
  have hMνnn : 0 ≤ Mν := (abs_nonneg _).trans (hMν0 (0, 0))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  obtain ⟨A0, A1, A2, hA1, hA2, hcut⟩ := cut_C2 (d := d)
  set K0 : ℝ := (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) + A1 * M +
    (3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Mν with hK0
  have hK0nn : 0 ≤ K0 := by
    have : 0 ≤ ∑ _i : Fin d, ∑ _j : Fin d, M * A2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hM0 hA2
    positivity
  choose ρf hρf1 hρf using fun (R : ℝ) (k : ℕ) =>
    tail_unif hfinite hsetwise T R ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  choose rμ hrμ1 hrμ using fun (k : ℕ) => mu_tail μ ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  obtain ⟨r, hr2, hrμr, hgap⟩ := exists_radii ρf rμ
  have hr1 : ∀ k, 1 ≤ r k := fun k => le_trans (one_le_pow₀ (by norm_num)) (hr2 k)
  have hrpos : ∀ k, 0 < r k := fun k => by linarith [hr1 k]
  have hmono : Monotone r := monotone_nat_of_le_succ fun k => by
    have := hgap k; have := hρf1 (2 * r k) k; linarith [hr1 k]
  set C : ℝ := 2 * K0 + 2 * Mν + 4 with hC
  have hCnn : 0 ≤ C := by positivity
  set Kn : ℕ := ⌈(2 + C * T) / ε⌉₊ + 1 with hKn
  have hKpos : (0 : ℝ) < Kn := by positivity
  -- approximation index
  choose N0 hN0 using fun k : ℕ => happrox (cut (r k)) (cut_cd _) (cut_cs (hrpos k)) T (1 / Kn)
    (by positivity)
  set n0 : ℕ := (Finset.range Kn).sup N0 with hn0
  choose Rn hRn using fun n : ℕ => htight1 n T ε hε
  refine ⟨2 * r (Kn - 1) + ∑ n ∈ Finset.range n0, |Rn n|, ?_⟩
  intro n t ht
  by_cases hn : n0 ≤ n
  swap
  · have hnlt : n ∈ Finset.range n0 := Finset.mem_range.2 (not_le.1 hn)
    refine le_trans (measure_mono fun w hw => ?_) (hRn n t ht)
    show Rn n < ‖X n t w‖
    have hw' : 2 * r (Kn - 1) + ∑ n ∈ Finset.range n0, |Rn n| < ‖X n t w‖ := hw
    have h1 : |Rn n| ≤ ∑ n ∈ Finset.range n0, |Rn n| :=
      Finset.single_le_sum (f := fun n => |Rn n|) (fun _ _ => abs_nonneg _) hnlt
    have h2 : 0 ≤ 2 * r (Kn - 1) := by linarith [hrpos (Kn - 1)]
    linarith [le_abs_self (Rn n)]
  have hsum0' : 0 ≤ ∑ n ∈ Finset.range n0, |Rn n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_trans (measure_mono fun w hw => ?_) (?_ : P n {w | 2 * r (Kn - 1) < ‖X n t w‖} ≤ _)
  · show 2 * r (Kn - 1) < ‖X n t w‖
    have hw' : 2 * r (Kn - 1) + ∑ n ∈ Finset.range n0, |Rn n| < ‖X n t w‖ := hw
    linarith
  have hXm := hXm n
  have hapk : ∀ k ∈ Finset.range Kn, |∫ w, cut (r k) (X n t w) ∂P n - ∫ w, cut (r k) (X n 0 w) ∂P n -
      ∫ w, PI (Lop a b ν (cut (r k))) (X n) 0 t w ∂P n| ≤ 1 / Kn := by
    intro k hk
    have hn' : N0 k ≤ n := le_trans (Finset.le_sup (f := N0) hk) hn
    obtain ⟨A0', A1', A2', hC2'⟩ := C2Bnd_of_cs (cut_cd (d := d) (r k)) (cut_cs (hrpos k))
    exact mp_expect_approx (a := a) (b := b) (ν := ν) hXm (cut_cd _) (cut_cs (hrpos k))
      (measurable_Lop ha hb ⟨M, hM⟩ hfinite hsetwise (cut_cd _))
      (Lop_bound_C2 hM hfinite hMν0 hC2') t
      (hN0 k n hn' 0 t bot_le ht 0 Fin.elim0 (fun i => i.elim0) Fin.elim0 (fun i => i.elim0))
  have hC2 : ∀ k, C2Bnd (cut (d := d) (r k)) A0 ((r k)⁻¹ * A1) ((r k)⁻¹ * A2) :=
    fun k => hcut _ (hr1 k)
  have hGm : ∀ k, Measurable (Lop a b ν (cut (r k))) :=
    fun k => measurable_Lop ha hb ⟨M, hM⟩ hfinite hsetwise (cut_cd _)
  have hGb' : ∀ k, ∃ B, ∀ z, |Lop a b ν (cut (r k)) z| ≤ B :=
    fun k => ⟨_, Lop_bound_C2 hM hfinite hMν0 (hC2 k)⟩
  choose B hB using hGb'
  -- pointwise lower bound of the summed generator
  have hlow : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T →
      -C ≤ ∑ k ∈ Finset.range Kn, Lop a b ν (cut (r k)) z := by
    intro z hz
    have hk : ∀ k, -((r k)⁻¹ * K0) - (2 * Mν * (sh r z.2 (k + 1) - sh r z.2 k) + 2 * (1 / 2) ^ k) ≤
        Lop a b ν (cut (r k)) z := by
      intro k
      have h1 := Lop_lower (a := a) (b := b) hM hfinite hMν (hC2 k)
        (fun x => ⟨cut_nonneg _ x, cut_le_one _ x⟩) (hrpos k) (fun x hx => cut_one (hrpos k) hx)
        (fun x hx => cut_zero (hrpos k) hx) z
      have h2 := e_bound hwi hMν r (fun k => ρf (2 * r k) k) (fun k => hρf1 _ k) hmono hgap
        (fun k z hz1 hz2 => hρf (2 * r k) k z hz1 hz2) k z hz
      have e : (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * ((r k)⁻¹ * A2)) + (r k)⁻¹ * A1 * M +
          (3 * ((r k)⁻¹ * A1) + 2 * ((d : ℝ) ^ 2 * ((r k)⁻¹ * A2))) * Mν = (r k)⁻¹ * K0 := by
        simp only [hK0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.range Kn) (fun k _ => hk k)
    have hinv : ∑ k ∈ Finset.range Kn, (r k)⁻¹ ≤ 2 := by
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_geometric_two_le Kn)
      rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) (hr2 k)
    have hsh := sum_sh r z.2 Kn
    have hgeo := sum_geometric_two_le Kn
    have hsumeq : ∑ k ∈ Finset.range Kn, (-((r k)⁻¹ * K0) -
        (2 * Mν * (sh r z.2 (k + 1) - sh r z.2 k) + 2 * (1 / 2 : ℝ) ^ k)) =
        -((∑ k ∈ Finset.range Kn, (r k)⁻¹) * K0) -
          (2 * Mν * ∑ k ∈ Finset.range Kn, (sh r z.2 (k + 1) - sh r z.2 k) +
            2 * ∑ k ∈ Finset.range Kn, (1 / 2 : ℝ) ^ k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsumeq] at hsum
    have := mul_le_mul_of_nonneg_right hinv hK0nn
    have := mul_le_mul_of_nonneg_left hsh (by positivity : (0 : ℝ) ≤ 2 * Mν)
    linarith
  have hGsm : Measurable (fun z => ∑ k ∈ Finset.range Kn, Lop a b ν (cut (r k)) z) :=
    Finset.measurable_sum _ fun k _ => hGm k
  have hGsb : ∀ z, |∑ k ∈ Finset.range Kn, Lop a b ν (cut (r k)) z| ≤ ∑ k ∈ Finset.range Kn, B k :=
    fun z => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hB k z)
  have hpath : ∀ w, -C * t ≤ ∑ k ∈ Finset.range Kn, PI (Lop a b ν (cut (r k))) (X n) 0 t w := by
    intro w
    unfold PI
    rw [← intervalIntegral.integral_finset_sum (fun k _ => intervalIntegrable_path hXm (hGm k) (hB k) w _ _)]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := ((0 : ℝ≥0) : ℝ)) (b := (t : ℝ))
      (f := fun _ => -C)
      (g := fun u => ∑ k ∈ Finset.range Kn, Lop a b ν (cut (r k)) (u.toNNReal, X n u.toNNReal w))
      (by simp) intervalIntegrable_const (intervalIntegrable_path hXm hGsm hGsb w _ _)
      (fun u hu => hlow _ (by
        show u.toNNReal ≤ T
        rw [Real.toNNReal_le_iff_le_coe]
        exact hu.2.trans (by exact_mod_cast ht)))
    rw [intervalIntegral.integral_const] at h1
    simp only [NNReal.coe_zero, sub_zero, smul_eq_mul] at h1 ⊢
    linarith
  have hPIint : ∀ k, Integrable (PI (Lop a b ν (cut (r k))) (X n) 0 t) (P n) :=
    fun k => integrable_PI hXm (hGm k) (hB k) bot_le
  have hE : -C * t - 1 ≤ ∑ k ∈ Finset.range Kn,
      (∫ w, cut (r k) (X n t w) ∂P n - ∫ w, cut (r k) (X n 0 w) ∂P n) := by
    have hPIsum : -C * t ≤ ∑ k ∈ Finset.range Kn, ∫ w, PI (Lop a b ν (cut (r k))) (X n) 0 t w ∂P n := by
      rw [← integral_finsetSum _ (fun k _ => hPIint k)]
      have := integral_mono (f := fun _ => -C * t)
        (g := fun w => ∑ k ∈ Finset.range Kn, PI (Lop a b ν (cut (r k))) (X n) 0 t w)
        (integrable_const (-C * t)) (integrable_finsetSum _ fun k _ => hPIint k) (fun w => hpath w)
      simpa using this
    have hk : ∀ k ∈ Finset.range Kn, ∫ w, PI (Lop a b ν (cut (r k))) (X n) 0 t w ∂P n - 1 / Kn ≤
        ∫ w, cut (r k) (X n t w) ∂P n - ∫ w, cut (r k) (X n 0 w) ∂P n := by
      intro k hk
      have := hapk k hk
      rw [abs_le] at this
      linarith [this.1]
    have hs := Finset.sum_le_sum hk
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have : (Kn : ℝ) * (1 / Kn) = 1 := by field_simp
    linarith
  have hcutint : ∀ k τ, Integrable (fun w => cut (d := d) (r k) (X n τ w)) (P n) := fun k τ =>
    Integrable.of_bound ((cut_cd _).continuous.measurable.comp (measurable_eval' hXm τ)).aestronglyMeasurable 1
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]; exact cut_le_one _ _)
  -- initial law
  have h0 : ∀ k, 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ ∫ w, cut (r k) (X n 0 w) ∂P n := by
    intro k
    have hmap : ∫ w, cut (r k) (X n 0 w) ∂P n = ∫ x, cut (r k) x ∂μ := by
      have := integral_map (μ := P n) (φ := X n 0) (f := cut (d := d) (r k))
        (measurable_eval' hXm 0).aemeasurable (cut_cd _).continuous.aestronglyMeasurable
      rw [h0 n] at this
      exact this.symm
    rw [hmap]
    set S := {x : EuclideanSpace ℝ (Fin d) | r k < ‖x‖} with hSdef
    have hS : MeasurableSet S := measurableSet_gt_norm _
    have hle : ∀ x, 1 - S.indicator 1 x ≤ cut (r k) x := by
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]; simp only [Pi.one_apply, sub_self]; exact cut_nonneg _ _
      · rw [indicator_of_notMem hx, cut_one (hrpos k) (not_lt.1 hx)]; simp
    have hSi : Integrable (S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) μ :=
      (integrable_indicator_iff hS).2 (integrableOn_const (measure_ne_top _ _))
    have hint := integral_mono (f := fun x => 1 - S.indicator 1 x) (g := cut (r k))
      ((integrable_const (1 : ℝ)).sub hSi)
      ((cut_cd _).continuous.integrable_of_hasCompactSupport (cut_cs (hrpos k))) hle
    rw [integral_sub (integrable_const (1 : ℝ)) hSi, integral_const, integral_indicator_one hS] at hint
    have hmu : μ.real S ≤ (1 / 2) ^ (k + 1) :=
      le_trans (measureReal_mono (fun x hx => lt_of_le_of_lt (hrμr k) hx)) (hrμ k)
    simp only [probReal_univ, smul_eq_mul, mul_one] at hint
    linarith
  set A := {w | 2 * r (Kn - 1) < ‖X n t w‖} with hAdef
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_norm.comp (measurable_eval' hXm t))
  have hAi : Integrable (A.indicator (1 : Ωs n → ℝ)) (P n) :=
    (integrable_indicator_iff hAm).2 (integrableOn_const (measure_ne_top _ _))
  have h1 : ∀ k ∈ Finset.range Kn, ∫ w, cut (r k) (X n t w) ∂P n ≤ 1 - (P n).real A := by
    intro k hk
    have hk' : r k ≤ r (Kn - 1) := hmono (by have := Finset.mem_range.1 hk; omega)
    have hle : ∀ w, cut (r k) (X n t w) ≤ 1 - A.indicator 1 w := by
      intro w
      by_cases hw : w ∈ A
      · have hw' : 2 * r (Kn - 1) < ‖X n t w‖ := hw
        rw [indicator_of_mem hw, cut_zero (hrpos k) (by linarith)]; simp
      · rw [indicator_of_notMem hw]; simp only [sub_zero]; exact cut_le_one _ _
    have := integral_mono (f := fun w => cut (r k) (X n t w)) (g := fun w => 1 - A.indicator 1 w)
      (hcutint k t) ((integrable_const (1 : ℝ)).sub hAi) hle
    rw [integral_sub (integrable_const (1 : ℝ)) hAi, integral_const, integral_indicator_one hAm] at this
    simpa only [probReal_univ, smul_eq_mul, mul_one] using this
  have hsum1 := Finset.sum_le_sum h1
  have hsum0 := Finset.sum_le_sum (s := Finset.range Kn) (fun k _ => h0 k)
  have hgeo : ∑ k ∈ Finset.range Kn, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
    have := sum_geometric_two_le Kn
    have e : ∑ k ∈ Finset.range Kn, (1 / 2 : ℝ) ^ (k + 1) =
        (1 / 2) * ∑ k ∈ Finset.range Kn, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  rw [Finset.sum_sub_distrib] at hE
  rw [Finset.sum_sub_distrib] at hsum0
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1 hsum0
  have ht' : (t : ℝ) ≤ T := ht
  have hCt : C * t ≤ C * T := mul_le_mul_of_nonneg_left ht' hCnn
  have hKlt : (2 + C * T) / ε < Kn := by
    have := Nat.le_ceil ((2 + C * T) / ε)
    rw [hKn]; push_cast; linarith
  have hPA0 : 0 ≤ (P n).real A := measureReal_nonneg
  have hKA : (Kn : ℝ) * (P n).real A ≤ 2 + C * T := by nlinarith
  have hPA : (P n).real A ≤ ε := by
    rw [div_lt_iff₀ hε] at hKlt
    nlinarith
  show P n A ≤ ENNReal.ofReal ε
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  exact hPA

end LevyENA

end

-- ===== Solutions.ENA.Main2A =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyENA
open LevyRC

variable {d : ℕ}

/-- a bump as a bounded continuous function -/
noncomputable def bcf {c : EuclideanSpace ℝ (Fin d)} (φ : ContDiffBump c) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨φ, φ.continuous⟩ 1 (fun x y => by
    show dist (φ x) (φ y) ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [φ.nonneg (x := x), φ.le_one (x := x), φ.nonneg (x := y), φ.le_one (x := y)])

lemma bcf_apply {c : EuclideanSpace ℝ (Fin d)} (φ : ContDiffBump c) (x : EuclideanSpace ℝ (Fin d)) :
    bcf φ x = φ x := rfl

lemma norm_bcf_le {c : EuclideanSpace ℝ (Fin d)} (φ : ContDiffBump c) : ‖bcf φ‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun x => by
    rw [bcf_apply, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one

/-- **Uniform stochastic continuity** for `s ≤ t`, approximate solutions. -/
theorem part2A (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (M : ℝ) (hM : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) (ha : Measurable a) (hb : Measurable b)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ)
    (htight1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε)
    (hcont1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε)
    (happrox : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
        ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
          ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
            |∫ w, (f (X n t w) - f (X n s w) -
                ∫ u in (s : ℝ)..(t : ℝ),
                  EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) :
    ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T → (t : ℝ) - s ≤ δ →
        (P n).real {w | ε < ‖X n t w - X n s w‖} ≤ ε := by
  intro T ε hε
  obtain ⟨R, hR⟩ := part1A d a b ν M hM ha hb hfinite hsetwise μ Ωs P X hXm h0 htight1 happrox T (ε / 2)
    (by positivity)
  obtain ⟨-, Mν, hMν0⟩ := hsetwise Set.univ MeasurableSet.univ
  set ρ : ℝ := ε / 5 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨F0, -, hF0fin, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) hρ0
  set F := hF0fin.toFinset with hF
  let ψb : ∀ c : EuclideanSpace ℝ (Fin d), ContDiffBump c := fun c =>
    ⟨ρ, 2 * ρ, hρ0, by linarith⟩
  let fb : ∀ c : EuclideanSpace ℝ (Fin d), ContDiffBump c := fun c =>
    ⟨2 * ρ, 4 * ρ, by linarith, by linarith⟩
  have hC2 : ∀ c, ∃ A0 A1 A2, C2Bnd (fb c : EuclideanSpace ℝ (Fin d) → ℝ) A0 A1 A2 := fun c =>
    C2Bnd_of_cs (fb c).contDiff (fb c).hasCompactSupport
  choose A0 A1 A2 hA012 using hC2
  set Kc : EuclideanSpace ℝ (Fin d) → ℝ := fun c => max ((1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2 c) +
    A1 c * M + (4 * A0 c + 3 * A1 c + 2 * ((d : ℝ) ^ 2 * A2 c)) * Mν) 0 with hKc
  set CF : ℝ := ∑ c ∈ F, Kc c with hCF
  have hCF0 : 0 ≤ CF := Finset.sum_nonneg fun c _ => le_max_right _ _
  set ε' : ℝ := ε / (4 * ((F.card : ℝ) + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  choose N0 hN0 using fun c : EuclideanSpace ℝ (Fin d) =>
    happrox (fb c) (fb c).contDiff (fb c).hasCompactSupport T ε' hε'0
  set n0 : ℕ := F.sup N0 with hn0
  choose δn hδn hδn' using fun n : ℕ => hcont1 n T ε hε
  set δ1 : ℝ := ∏ n ∈ Finset.range n0, min 1 (δn n) with hδ1
  have hδ1pos : 0 < δ1 := Finset.prod_pos fun n _ => lt_min one_pos (hδn n)
  have hδ1le : ∀ n ∈ Finset.range n0, δ1 ≤ δn n := by
    intro n hn
    calc δ1 ≤ min 1 (δn n) := by
          rw [hδ1, ← Finset.mul_prod_erase _ _ hn]
          refine mul_le_of_le_one_right (le_min zero_le_one (hδn n).le) ?_
          exact Finset.prod_le_one (fun m _ => le_min zero_le_one (hδn m).le) fun m _ => min_le_left _ _
      _ ≤ δn n := min_le_right _ _
  refine ⟨min (ε / (4 * (CF + 1))) δ1, lt_min (by positivity) hδ1pos, ?_⟩
  intro n s t hst ht hδ
  by_cases hn : n0 ≤ n
  swap
  · have hnr : n ∈ Finset.range n0 := Finset.mem_range.2 (not_le.1 hn)
    have hd : dist s t ≤ δn n := by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
      exact hδ.trans ((min_le_right _ _).trans (hδ1le n hnr))
    have := hδn' n s t (hst.trans ht) ht hd
    exact ENNReal.toReal_le_of_le_ofReal hε.le this
  have hδ' : (t : ℝ) - s ≤ ε / (4 * (CF + 1)) := hδ.trans (min_le_left _ _)
  have hXm := hXm n
  have hLb : ∀ c, ∀ z, |Lop a b ν (fb c) z| ≤ Kc c := fun c z =>
    (Lop_bound_C2 hM hfinite hMν0 (hA012 c) z).trans (le_max_left _ _)
  have hLm : ∀ c, Measurable (Lop a b ν (fb c)) := fun c =>
    measurable_Lop ha hb ⟨M, hM⟩ hfinite hsetwise (fb c).contDiff
  -- each localized term is small
  have hterm : ∀ c ∈ F, ∫ w, ψb c (X n s w) * (1 - fb c (X n t w)) ∂P n ≤ Kc c * ((t : ℝ) - s) + ε' := by
    intro c hcF
    have hnc : N0 c ≤ n := le_trans (Finset.le_sup (f := N0) hcF) hn
    have happ := hN0 c n hnc s t hst ht 1 (fun _ => s) (fun _ => le_rfl) (fun _ => bcf (ψb c))
      (fun _ => norm_bcf_le _)
    have h := mp_split_approx (a := a) (b := b) (ν := ν) hXm (fb c).contDiff (fb c).hasCompactSupport
      (hLm c) (hLb c) hst (n := 1) (fun _ => s) (fun _ => bcf (ψb c)) happ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, bcf_apply] at h
    have hpt : ∀ w, ψb c (X n s w) * (1 - fb c (X n t w)) =
        -((fb c (X n t w) - fb c (X n s w)) * ψb c (X n s w)) := by
      intro w
      by_cases hψ : ψb c (X n s w) = 0
      · rw [hψ]; ring
      · have hmem : X n s w ∈ Function.support (ψb c : EuclideanSpace ℝ (Fin d) → ℝ) := hψ
        rw [(ψb c).support_eq] at hmem
        have h1 : fb c (X n s w) = 1 := (fb c).one_of_mem_closedBall (Metric.ball_subset_closedBall hmem)
        rw [h1]; ring
    rw [integral_congr_ae (ae_of_all _ hpt), integral_neg]
    have hb1 : ∀ w, |PI (Lop a b ν (fb c)) (X n) s t w * ψb c (X n s w)| ≤ Kc c * ((t : ℝ) - s) := by
      intro w
      rw [abs_mul]
      have e1 := abs_PI_le (Lop a b ν (fb c)) (X n) (hLb c) hst w
      have e2 : |(ψb c : EuclideanSpace ℝ (Fin d) → ℝ) (X n s w)| ≤ 1 := by
        rw [abs_of_nonneg (ψb c).nonneg]; exact (ψb c).le_one
      calc _ ≤ Kc c * ((t : ℝ) - s) * 1 := mul_le_mul e1 e2 (abs_nonneg _) ((abs_nonneg _).trans e1)
        _ = _ := mul_one _
    have h3 : ∫ w, |PI (Lop a b ν (fb c)) (X n) s t w * ψb c (X n s w)| ∂P n ≤ Kc c * ((t : ℝ) - s) := by
      have := integral_mono_of_nonneg (μ := P n) (f := fun w => |PI (Lop a b ν (fb c)) (X n) s t w * ψb c (X n s w)|)
        (g := fun _ => Kc c * ((t : ℝ) - s)) (ae_of_all _ fun w => abs_nonneg _) (integrable_const _)
        (ae_of_all _ hb1)
      simpa using this
    have h4 := abs_integral_le_integral_abs (μ := P n)
      (f := fun w => PI (Lop a b ν (fb c)) (X n) s t w * ψb c (X n s w))
    have := neg_abs_le (∫ w, PI (Lop a b ν (fb c)) (X n) s t w * ψb c (X n s w) ∂P n)
    rw [abs_le] at h
    linarith [h.1]
  -- integrability
  have hψm : ∀ c, Measurable (fun w => ψb c (X n s w)) := fun c =>
    (ψb c).continuous.measurable.comp (measurable_eval' hXm s)
  have hfm : ∀ c, Measurable (fun w => fb c (X n t w)) := fun c =>
    (fb c).continuous.measurable.comp (measurable_eval' hXm t)
  have hgi : ∀ c, Integrable (fun w => ψb c (X n s w) * (1 - fb c (X n t w))) (P n) := fun c =>
    Integrable.of_bound ((hψm c).mul (measurable_const.sub (hfm c))).aestronglyMeasurable 1
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        have e1 : |(ψb c : EuclideanSpace ℝ (Fin d) → ℝ) (X n s w)| ≤ 1 := by
          rw [abs_of_nonneg (ψb c).nonneg]; exact (ψb c).le_one
        have e2 : |1 - (fb c : EuclideanSpace ℝ (Fin d) → ℝ) (X n t w)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(fb c).nonneg (x := X n t w), (fb c).le_one (x := X n t w)]
        calc _ ≤ 1 * 1 := mul_le_mul e1 e2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  set E := {w | ε < ‖X n t w - X n s w‖} with hE
  set B := {w | R < ‖X n s w‖} with hB
  have hEm : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_norm.comp ((measurable_eval' hXm t).sub (measurable_eval' hXm s)))
  have hBm : MeasurableSet B := measurableSet_lt measurable_const
    (measurable_norm.comp (measurable_eval' hXm s))
  have hEi : Integrable (E.indicator (1 : Ωs n → ℝ)) (P n) :=
    (integrable_indicator_iff hEm).2 (integrableOn_const (measure_ne_top _ _))
  have hBi : Integrable (B.indicator (1 : Ωs n → ℝ)) (P n) :=
    (integrable_indicator_iff hBm).2 (integrableOn_const (measure_ne_top _ _))
  have hpt : ∀ w, E.indicator 1 w ≤ B.indicator 1 w +
      ∑ c ∈ F, ψb c (X n s w) * (1 - fb c (X n t w)) := by
    intro w
    have hnn : ∀ c, 0 ≤ ψb c (X n s w) * (1 - fb c (X n t w)) := fun c =>
      mul_nonneg (ψb c).nonneg (by linarith [(fb c).le_one (x := X n t w)])
    have hsum0 : 0 ≤ ∑ c ∈ F, ψb c (X n s w) * (1 - fb c (X n t w)) := Finset.sum_nonneg fun c _ => hnn c
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]
      by_cases hwB : w ∈ B
      · rw [indicator_of_mem hwB]; simp only [Pi.one_apply]; linarith
      · rw [indicator_of_notMem hwB, zero_add]
        have hxs : X n s w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 hwB
        obtain ⟨c, hcF, hc⟩ := mem_iUnion₂.1 (hcov hxs)
        have hcF' : c ∈ F := hF0fin.mem_toFinset.2 hcF
        have hψ1 : ψb c (X n s w) = 1 := (ψb c).one_of_mem_closedBall (Metric.ball_subset_closedBall hc)
        have hf0 : fb c (X n t w) = 0 := by
          refine (fb c).zero_of_le_dist ?_
          have hw' : ε < ‖X n t w - X n s w‖ := hw
          have h1 : dist (X n s w) c < ρ := hc
          rw [dist_eq_norm] at h1 ⊢
          have h2 : ‖X n t w - X n s w‖ ≤ ‖X n t w - c‖ + ‖X n s w - c‖ := by
            have := norm_sub_le (X n t w - c) (X n s w - c)
            simpa using this
          show 4 * ρ ≤ ‖X n t w - c‖
          linarith
        have := Finset.single_le_sum (f := fun c => ψb c (X n s w) * (1 - fb c (X n t w)))
          (fun c _ => hnn c) hcF'
        simp only [hψ1, hf0, sub_zero, mul_one] at this
        simpa using this
    · rw [indicator_of_notMem hw]
      have := Set.indicator_nonneg (s := B) (f := (1 : Ωs n → ℝ)) (fun _ _ => zero_le_one) w
      linarith
  have hint := integral_mono (f := E.indicator 1)
    (g := fun w => B.indicator 1 w + ∑ c ∈ F, ψb c (X n s w) * (1 - fb c (X n t w)))
    hEi (hBi.add (integrable_finsetSum _ fun c _ => hgi c)) hpt
  rw [integral_indicator_one hEm, integral_add hBi (integrable_finsetSum _ fun c _ => hgi c),
    integral_indicator_one hBm, integral_finsetSum _ fun c _ => hgi c] at hint
  have hPB : (P n).real B ≤ ε / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hR n s (hst.trans ht))
  have hsumle : ∑ c ∈ F, ∫ w, ψb c (X n s w) * (1 - fb c (X n t w)) ∂P n ≤
      CF * ((t : ℝ) - s) + F.card * ε' := by
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.2 (by exact_mod_cast hst)
  have hCδ : CF * ((t : ℝ) - s) ≤ ε / 4 := by
    calc CF * ((t : ℝ) - s) ≤ CF * (ε / (4 * (CF + 1))) := mul_le_mul_of_nonneg_left hδ' hCF0
      _ ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hFε : (F.card : ℝ) * ε' ≤ ε / 4 := by
    rw [hε', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end LevyENA

end

-- ===== Solutions.ENA.Final =====
section
open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal BoundedContinuousFunction

theorem LevyENA.final (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ)
    (htight1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε)
    (hcont1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε)
    (happrox : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
        ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
          ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
            |∫ w, (f (X n t w) - f (X n s w) -
                ∫ u in (s : ℝ)..(t : ℝ),
                  EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) :
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ n, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε) ∧
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) := by
  obtain ⟨M, hM⟩ := hbounded
  refine ⟨LevyENA.part1A d a b ν M hM ha hb hfinite hsetwise μ Ωs P X hXm h0 htight1 happrox, ?_⟩
  intro T ε hε
  obtain ⟨δ, hδ, hmain⟩ := LevyENA.part2A d a b ν M hM ha hb hfinite hsetwise μ Ωs P X hXm h0
    htight1 hcont1 happrox T ε hε
  refine ⟨δ, hδ, ?_⟩
  intro n s t hs ht hst
  rw [NNReal.dist_eq] at hst
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  rcases le_total s t with h | h
  · exact hmain n s t h ht (le_trans (le_abs_self _) (by rw [abs_sub_comm]; exact hst))
  · have e : {w | ε < ‖X n t w - X n s w‖} = {w | ε < ‖X n s w - X n t w‖} := by
      ext w; simp only [Set.mem_setOf_eq, norm_sub_rev]
    rw [e]
    exact hmain n t s h hs (le_trans (le_abs_self _) hst)

end


open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal BoundedContinuousFunction


theorem solution (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ)
    (htight1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε)
    (hcont1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε)
    (happrox : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
        ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
          ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
            |∫ w, (f (X n t w) - f (X n s w) -
                ∫ u in (s : ℝ)..(t : ℝ),
                  EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) :
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ n, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε) ∧
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) :=
  LevyENA.final d a b ν ha hb hbounded hfinite hsetwise μ Ωs P X hXm h0 htight1 hcont1 happrox
