-- Prove2me | solution 1 for EthierKurtz.levy_type_rcll_modification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:28:01.074039+00:00
-- url     : https://prove2.me/submissions/39384313-0e32-47b2-8f34-7d1cd6555ce4

import Mathlib
import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

/-! ## Module C2 -/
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

/-! ## Module Gen -/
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

/-! ## Module Base -/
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

/-! ## Module Sub -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace LevyRC

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- dyadic grid points -/
noncomputable def dy (m k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ m

lemma dy_mono (m : ℕ) : Monotone (dy m) := fun i j hij => by
  unfold dy; gcongr

lemma dy_le_iff (m k : ℕ) (N : ℕ) : dy m k ≤ N ↔ k ≤ N * 2 ^ m := by
  unfold dy
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

lemma dy_two_mul (m k : ℕ) : dy (m + 1) (2 * k) = dy m k := by
  unfold dy; push_cast; rw [pow_succ]; field_simp

/-- the grid filtration -/
noncomputable def gridFil {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (m : ℕ) : Filtration ℕ mΩ where
  seq k := Fil X (dy m k)
  mono' _ _ h := Fil_mono X (dy_mono m h)
  le' k := Fil_le hX _

/-- the compensated grid process `f(X_t) + C t` -/
noncomputable def Sp (f : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (k : ℕ) (w : Ω) : ℝ :=
  f (X (dy m k) w) + C * dy m k

section
variable {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ}

theorem sub_Sp (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C)
    (hmp : MPf P X f G) (m : ℕ) : Submartingale (Sp f C X m) (gridFil hX m) P := by
  have hmeas : ∀ k, Measurable (Sp f C X m k) := fun k =>
    (hf.measurable.comp (measurable_eval' hX _)).add measurable_const
  have hint : ∀ k, Integrable (Sp f C X m k) P := fun k =>
    Integrable.of_bound (hmeas k).aestronglyMeasurable (B + |C * dy m k|) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; unfold Sp
      exact (abs_add_le _ _).trans (by linarith [hfB (X (dy m k) w)]))
  refine submartingale_of_setIntegral_le ?_ hint ?_
  · intro k
    exact (((hf.measurable.comp (measurable_Fil X (le_refl (dy m k)))).add
      measurable_const)).stronglyMeasurable
  · intro i j hij A hA
    have hst : dy m i ≤ dy m j := dy_mono m hij
    have h0 := setIntegral_mpInc (P := P) hX hf hG hfB hGC hmp hst A hA
    have hAm : MeasurableSet A := Fil_le hX _ A hA
    have hint' := integrable_mpInc (P := P) hX hf hG hfB hGC hst
    have hnn : ∀ w, 0 ≤ PI G X (dy m i) (dy m j) w + C * ((dy m j : ℝ) - dy m i) := fun w => by
      have := abs_PI_le G X hGC hst w
      have := neg_abs_le (PI G X (dy m i) (dy m j) w)
      linarith
    have hint2 : Integrable (fun w => PI G X (dy m i) (dy m j) w + C * ((dy m j : ℝ) - dy m i)) P :=
      Integrable.of_bound ((measurable_PI hX hG _ _).add measurable_const).aestronglyMeasurable
        (C * ((dy m j : ℝ) - dy m i) + |C * ((dy m j : ℝ) - dy m i)|) (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs]
          refine (abs_add_le _ _).trans ?_
          have := abs_PI_le G X hGC hst w
          linarith)
    have e : Sp f C X m j = fun w => mpInc f G X (dy m i) (dy m j) w +
        (PI G X (dy m i) (dy m j) w + C * ((dy m j : ℝ) - dy m i)) + Sp f C X m i w := by
      funext w; unfold Sp mpInc; ring
    have hsplit : ∫ w in A, Sp f C X m j w ∂P = (∫ w in A, mpInc f G X (dy m i) (dy m j) w ∂P +
        ∫ w in A, (PI G X (dy m i) (dy m j) w + C * ((dy m j : ℝ) - dy m i)) ∂P) +
        ∫ w in A, Sp f C X m i w ∂P := by
      rw [e, integral_add (f := fun w => mpInc f G X (dy m i) (dy m j) w +
        (PI G X (dy m i) (dy m j) w + C * ((dy m j : ℝ) - dy m i))) (g := Sp f C X m i)
        (hint'.add hint2).integrableOn (hint i).integrableOn,
        integral_add (f := fun w => mpInc f G X (dy m i) (dy m j) w)
        (g := fun w => PI G X (dy m i) (dy m j) w + C * ((dy m j : ℝ) - dy m i))
        hint'.integrableOn hint2.integrableOn]
    rw [hsplit, h0, zero_add]
    have : 0 ≤ ∫ w in A, (PI G X (dy m i) (dy m j) w + C * ((dy m j : ℝ) - dy m i)) ∂P :=
      setIntegral_nonneg hAm fun w _ => hnn w
    linarith

end

/-! ### chains and upcrossings -/

lemma upc_chain {f : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) {ω : Ω} {K : ℕ} (s t : ℕ → ℕ)
    (h1 : ∀ i < K, s i ≤ t i) (h2 : ∀ i, i + 1 < K → t i < s (i + 1))
    (hs : ∀ i < K, f (s i) ω < a) (ht : ∀ i < K, b < f (t i) ω) :
    ∀ k, k + 1 ≤ K → k + 1 ≤ upcrossingsBefore a b f (t k + 1) ω := by
  intro k
  induction k with
  | zero =>
    intro hK
    have := upcrossingsBefore_lt_of_exists_upcrossing (f := f) (ω := ω) (N := 0) hab
      (Nat.zero_le (s 0)) (hs 0 (by omega)) (h1 0 (by omega)) (ht 0 (by omega))
    rw [upcrossingsBefore_zero] at this
    omega
  | succ k ih =>
    intro hK
    have ih' := ih (by omega)
    have := upcrossingsBefore_lt_of_exists_upcrossing (f := f) (ω := ω) (N := t k + 1) hab
      (h2 k (by omega)) (hs (k + 1) (by omega)) (h1 (k + 1) (by omega)) (ht (k + 1) (by omega))
    omega

/-- existence of a `K`-chain of the path `φ` across `(a,b)` on the level-`M` grid of `[0,N]` -/
def HasChain (φ : ℝ≥0 → ℝ) (a b : ℝ) (K M N : ℕ) : Prop :=
  ∃ s t : Fin K → ℕ, (∀ i, s i ≤ t i ∧ t i ≤ N * 2 ^ M ∧ φ (dy M (s i)) < a ∧ b < φ (dy M (t i))) ∧
    ∀ i j : Fin K, i.val + 1 = j.val → t i < s j

lemma HasChain.mono {φ : ℝ≥0 → ℝ} {a b : ℝ} {K M N : ℕ} (h : HasChain φ a b K M N) :
    HasChain φ a b K (M + 1) N := by
  obtain ⟨s, t, h1, h2⟩ := h
  refine ⟨fun i => 2 * s i, fun i => 2 * t i, fun i => ⟨by show 2 * s i ≤ 2 * t i; have := (h1 i).1; omega, ?_, ?_, ?_⟩,
    fun i j hij => by show 2 * t i < 2 * s j; have := h2 i j hij; omega⟩
  · show 2 * t i ≤ N * 2 ^ (M + 1)
    have := (h1 i).2.1; rw [pow_succ]; nlinarith
  · rw [dy_two_mul]; exact (h1 i).2.2.1
  · rw [dy_two_mul]; exact (h1 i).2.2.2

lemma HasChain.mono' {φ : ℝ≥0 → ℝ} {a b : ℝ} {K M M' N : ℕ} (h : HasChain φ a b K M N) (hM : M ≤ M') :
    HasChain φ a b K M' N := by
  induction hM with
  | refl => exact h
  | step _ ih => exact ih.mono

lemma upc_of_hasChain {S : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) {ω : Ω} {K M N : ℕ}
    (h : HasChain (fun q => S 0 ω) a b K M N → True) : True := trivial

/-- a chain of the path forces upcrossings of the grid process -/
lemma le_upc_of_hasChain {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a < b) {ω : Ω} {K M N : ℕ}
    (h : HasChain (fun q => f (X q ω) + C * q) a b K M N) :
    K ≤ upcrossingsBefore a b (Sp f C X M) (N * 2 ^ M + 1) ω := by
  obtain ⟨s, t, h1, h2⟩ := h
  rcases Nat.eq_zero_or_pos K with hK | hK
  · omega
  let s' : ℕ → ℕ := fun i => if hi : i < K then s ⟨i, hi⟩ else 0
  let t' : ℕ → ℕ := fun i => if hi : i < K then t ⟨i, hi⟩ else 0
  have key := upc_chain (f := Sp f C X M) hab (ω := ω) (K := K) s' t'
    (fun i hi => by simp only [s', t', dif_pos hi]; exact (h1 ⟨i, hi⟩).1)
    (fun i hi => by
      simp only [s', t', dif_pos hi, dif_pos (show i < K by omega)]
      exact h2 ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl)
    (fun i hi => by simp only [s', dif_pos hi]; exact (h1 ⟨i, hi⟩).2.2.1)
    (fun i hi => by simp only [t', dif_pos hi]; exact (h1 ⟨i, hi⟩).2.2.2) (K - 1) (by omega)
  have hle : t' (K - 1) + 1 ≤ N * 2 ^ M + 1 := by
    simp only [t', dif_pos (show K - 1 < K by omega)]
    have := (h1 ⟨K - 1, by omega⟩).2.1; omega
  have hmono := upcrossingsBefore_mono (a := a) (b := b) (f := Sp f C X M) hab hle ω
  rw [Nat.sub_add_cancel hK] at key
  exact key.trans hmono

lemma measurableSet_hasChain {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {C : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (a b : ℝ) (K M N : ℕ) :
    MeasurableSet {ω | HasChain (fun q => f (X q ω) + C * q) a b K M N} := by
  have e : {ω | HasChain (fun q => f (X q ω) + C * q) a b K M N} =
      ⋃ (s : Fin K → ℕ) (t : Fin K → ℕ), ({ω | ∀ i, f (X (dy M (s i)) ω) + C * dy M (s i) < a ∧
        b < f (X (dy M (t i)) ω) + C * dy M (t i)} ∩
        {_ω | (∀ i, s i ≤ t i ∧ t i ≤ N * 2 ^ M) ∧ ∀ i j : Fin K, i.val + 1 = j.val → t i < s j}) := by
    ext ω; simp only [HasChain, mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨s, t, h1, h2⟩
      exact ⟨s, t, fun i => ⟨(h1 i).2.2.1, (h1 i).2.2.2⟩, fun i => ⟨(h1 i).1, (h1 i).2.1⟩, h2⟩
    · rintro ⟨s, t, h1, h2, h3⟩
      exact ⟨s, t, fun i => ⟨(h2 i).1, (h2 i).2, (h1 i).1, (h1 i).2⟩, h3⟩
  rw [e]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  have hm : ∀ q, Measurable (fun ω => f (X q ω) + C * q) := fun q =>
    (hf.measurable.comp (measurable_eval' hX q)).add measurable_const
  simp only [setOf_forall, setOf_and]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_lt (hm _) measurable_const).inter (measurableSet_lt measurable_const (hm _))

/-- **Chain bound**: the probability of a `K`-chain at any level is at most `c/K`. -/
theorem prob_hasChain_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hf : Continuous f)
    (hG : Measurable G) {B C : ℝ} (hfB : ∀ x, |f x| ≤ B) (hGC : ∀ z, |G z| ≤ C)
    (hmp : MPf P X f G) {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K) (M N : ℕ) :
    P.real {ω | HasChain (fun q => f (X q ω) + C * q) a b K M N} ≤
      (B + |C| * (N + 1) + |a|) / ((b - a) * K) := by
  have hsub := sub_Sp (P := P) hX hf hG hfB hGC hmp M
  set L := N * 2 ^ M + 1
  have hU := hsub.mul_integral_upcrossingsBefore_le_integral_pos_part a b L
  have hUi : Integrable (fun ω => (upcrossingsBefore a b (Sp f C X M) L ω : ℝ)) P :=
    hsub.stronglyAdapted.integrable_upcrossingsBefore hab
  -- bound on the positive part
  have hL : (dy M L : ℝ) ≤ N + 1 := by
    unfold dy; simp only [L]; push_cast
    rw [div_le_iff₀ (by positivity), add_mul, one_mul]
    have : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
    nlinarith
  have hpos : ∫ ω, (Sp f C X M L ω - a)⁺ ∂P ≤ B + |C| * (N + 1) + |a| := by
    calc ∫ ω, (Sp f C X M L ω - a)⁺ ∂P ≤ ∫ _ω, (B + |C| * (N + 1) + |a|) ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => posPart_nonneg _) (integrable_const _)
            (ae_of_all _ fun ω => ?_)
          simp only
          refine sup_le ?_ (by
            have := abs_nonneg a; have := abs_nonneg C
            have := (abs_nonneg (f 0)).trans (hfB 0); positivity)
          unfold Sp
          have h1 := (le_abs_self _).trans (hfB (X (dy M L) ω))
          have h2 : C * dy M L ≤ |C| * (N + 1) := by
            calc C * dy M L ≤ |C| * dy M L := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
              _ ≤ |C| * (N + 1) := mul_le_mul_of_nonneg_left hL (abs_nonneg C)
          have h3 := neg_abs_le a
          linarith
      _ = B + |C| * (N + 1) + |a| := by simp
  -- Markov
  have hsubset : {ω | HasChain (fun q => f (X q ω) + C * q) a b K M N} ⊆
      {ω | (K : ℝ) ≤ (upcrossingsBefore a b (Sp f C X M) L ω : ℝ)} := fun ω hω => by
    simp only [mem_setOf_eq]; exact_mod_cast le_upc_of_hasChain hab hω
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω => Nat.cast_nonneg _) hUi
    (K : ℝ)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : P.real {ω | HasChain (fun q => f (X q ω) + C * q) a b K M N} ≤
      P.real {ω | (K : ℝ) ≤ (upcrossingsBefore a b (Sp f C X M) L ω : ℝ)} :=
    measureReal_mono hsubset
  rw [le_div_iff₀ (by positivity)]
  calc P.real {ω | HasChain (fun q => f (X q ω) + C * q) a b K M N} * ((b - a) * K)
      ≤ P.real {ω | (K : ℝ) ≤ (upcrossingsBefore a b (Sp f C X M) L ω : ℝ)} * ((b - a) * K) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (b - a) * (K * P.real {ω | (K : ℝ) ≤ (upcrossingsBefore a b (Sp f C X M) L ω : ℝ)}) := by ring
    _ ≤ (b - a) * ∫ ω, (upcrossingsBefore a b (Sp f C X M) L ω : ℝ) ∂P := by gcongr
    _ ≤ _ := hU.trans hpos

end LevyRC

end

/-! ## Module Lim -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace LevyRC

/-- level-`M` dyadics -/
def Dyl (M : ℕ) : Set ℝ≥0 := range (dy M)

/-- all dyadics -/
def Dy : Set ℝ≥0 := ⋃ M, Dyl M

lemma dy_lift (M k j : ℕ) : dy M k = dy (M + j) (k * 2 ^ j) := by
  unfold dy; push_cast; rw [pow_add]; field_simp

lemma Dyl_mono {M M' : ℕ} (h : M ≤ M') : Dyl M ⊆ Dyl M' := by
  rintro _ ⟨k, rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨k * 2 ^ j, (dy_lift M k j).symm⟩

lemma dy_le_dy_iff (M k k' : ℕ) : dy M k ≤ dy M k' ↔ k ≤ k' := by
  unfold dy; rw [div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl

lemma dy_lt_dy_iff (M k k' : ℕ) : dy M k < dy M k' ↔ k < k' := by
  unfold dy; rw [div_lt_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl

/-- right approximants -/
noncomputable def qr (n : ℕ) (t : ℝ≥0) : ℝ≥0 := dy n (⌊(t : ℝ) * 2 ^ n⌋₊ + 1)

lemma qr_mem (n : ℕ) (t : ℝ≥0) : qr n t ∈ Dy := mem_iUnion.2 ⟨n, ⟨_, rfl⟩⟩

lemma lt_qr (n : ℕ) (t : ℝ≥0) : t < qr n t := by
  unfold qr dy
  rw [← NNReal.coe_lt_coe]; push_cast
  rw [lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

lemma qr_le (n : ℕ) (t : ℝ≥0) : (qr n t : ℝ) ≤ t + 1 / 2 ^ n := by
  unfold qr dy; push_cast
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  have := Nat.floor_le (show (0:ℝ) ≤ t * 2 ^ n by positivity)
  linarith

lemma tendsto_qr (t : ℝ≥0) : Tendsto (fun n => qr n t) atTop (𝓝[Dy ∩ Ioi t] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨qr_mem n t, lt_qr n t⟩⟩
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun n : ℕ => (t : ℝ) + 1 / 2 ^ n) atTop (𝓝 t) := by
    simpa [one_div, inv_pow] using (tendsto_const_nhds (x := (t:ℝ))).add
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun n => (lt_qr n t).le) (fun n => qr_le n t)

instance neBot_right (t : ℝ≥0) : (𝓝[Dy ∩ Ioi t] t).NeBot := (tendsto_qr t).neBot

/-- left approximants (for `t > 0`, eventually in `(0,t)`) -/
noncomputable def ql (n : ℕ) (t : ℝ≥0) : ℝ≥0 := dy n (⌈(t : ℝ) * 2 ^ n⌉₊ - 1)

lemma ql_mem (n : ℕ) (t : ℝ≥0) : ql n t ∈ Dy := mem_iUnion.2 ⟨n, ⟨_, rfl⟩⟩

lemma ql_lt {n : ℕ} {t : ℝ≥0} (ht : 0 < t) : ql n t < t := by
  unfold ql dy
  have hpos : 0 < (t : ℝ) * 2 ^ n := by positivity
  have hc : 1 ≤ ⌈(t : ℝ) * 2 ^ n⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; exact hpos)
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [Nat.cast_sub hc, div_lt_iff₀ (by positivity)]
  push_cast
  have := Nat.ceil_lt_add_one hpos.le
  linarith

lemma le_ql {n : ℕ} {t : ℝ≥0} (ht : 0 < t) : (t : ℝ) - 1 / 2 ^ n ≤ ql n t := by
  unfold ql dy
  have hpos : 0 < (t : ℝ) * 2 ^ n := by positivity
  have hc : 1 ≤ ⌈(t : ℝ) * 2 ^ n⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; exact hpos)
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [Nat.cast_sub hc, le_div_iff₀ (by positivity), sub_mul, one_div, inv_mul_cancel₀ (by positivity)]
  push_cast
  have := Nat.le_ceil ((t : ℝ) * 2 ^ n)
  linarith

lemma tendsto_ql {t : ℝ≥0} (ht : 0 < t) : Tendsto (fun n => ql n t) atTop (𝓝[Dy ∩ Iio t] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨ql_mem n t, ql_lt ht⟩⟩
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun n : ℕ => (t : ℝ) - 1 / 2 ^ n) atTop (𝓝 t) := by
    simpa [one_div, inv_pow] using (tendsto_const_nhds (x := (t:ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => le_ql ht) (fun n => by exact_mod_cast (ql_lt ht).le)

instance neBot_left {t : ℝ≥0} [h : Fact (0 < t)] : (𝓝[Dy ∩ Iio t] t).NeBot := (tendsto_ql h.out).neBot

/-! ### chains from oscillation -/

/-- real-time chains: `s₀ ≤ t₀ < s₁ ≤ t₁ < ...`, all dyadic, inside `(lo, hi)` -/
def RChain (φ : ℝ≥0 → ℝ) (a b : ℝ) (K : ℕ) (lo hi : ℝ≥0) : Prop :=
  ∃ s t : ℕ → ℝ≥0, (∀ i < K, s i ∈ Dy ∧ t i ∈ Dy ∧ lo < s i ∧ s i ≤ t i ∧ t i < hi ∧
    φ (s i) < a ∧ b < φ (t i)) ∧ ∀ i, i + 1 < K → t i < s (i + 1)

lemma frequently_exists {S : Set ℝ≥0} {t : ℝ≥0} {p : ℝ≥0 → Prop}
    (h : ∃ᶠ q in 𝓝[S] t, p q) {V : Set ℝ≥0} (hV : V ∈ 𝓝 t) : ∃ q ∈ S, q ∈ V ∧ p q := by
  have h0 : ∀ᶠ q in 𝓝[S] t, q ∈ S := self_mem_nhdsWithin
  have h1 : ∀ᶠ q in 𝓝[S] t, q ∈ S ∧ q ∈ V := h0.and (mem_nhdsWithin_of_mem_nhds hV)
  obtain ⟨q, hq, ⟨hS, hV⟩⟩ := (h.and_eventually h1).exists
  exact ⟨q, hS, hV, hq⟩

lemma rchain_right {φ : ℝ≥0 → ℝ} {a b : ℝ} {t : ℝ≥0}
    (ha : ∃ᶠ q in 𝓝[Dy ∩ Ioi t] t, φ q < a) (hb : ∃ᶠ q in 𝓝[Dy ∩ Ioi t] t, b < φ q) :
    ∀ K u, t < u → RChain φ a b K t u := by
  intro K
  induction K with
  | zero => intro u _; exact ⟨fun _ => 0, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ K ih =>
    intro u htu
    obtain ⟨tl, ⟨htlD, httl⟩, htlu, htlb⟩ := frequently_exists hb (Iio_mem_nhds htu)
    obtain ⟨sl, ⟨hslD, htsl⟩, hsltl, hsla⟩ := frequently_exists ha (Iio_mem_nhds httl)
    obtain ⟨s, tt, h1, h2⟩ := ih sl htsl
    refine ⟨fun i => if i < K then s i else sl, fun i => if i < K then tt i else tl, ?_, ?_⟩
    · intro i hi
      by_cases hiK : i < K
      · simp only [if_pos hiK]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 i hiK
        exact ⟨a1, a2, a3, a4, a5.trans (hsltl.trans htlu), a6, a7⟩
      · simp only [if_neg hiK]
        exact ⟨hslD, htlD, htsl, hsltl.le, htlu, hsla, htlb⟩
    · intro i hi
      by_cases hiK : i + 1 < K
      · simp only [if_pos hiK, if_pos (show i < K by omega)]; exact h2 i hiK
      · have hi' : i + 1 = K := by omega
        simp only [if_pos (show i < K by omega), if_neg (show ¬ i + 1 < K by omega)]
        exact (h1 i (by omega)).2.2.2.2.1

lemma rchain_left {φ : ℝ≥0 → ℝ} {a b : ℝ} {t : ℝ≥0}
    (ha : ∃ᶠ q in 𝓝[Dy ∩ Iio t] t, φ q < a) (hb : ∃ᶠ q in 𝓝[Dy ∩ Iio t] t, b < φ q) :
    ∀ K u, u < t → RChain φ a b K u t := by
  intro K
  induction K with
  | zero => intro u _; exact ⟨fun _ => 0, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ K ih =>
    intro u hut
    obtain ⟨sf, ⟨hsfD, hsft⟩, hsfu, hsfa⟩ := frequently_exists ha (Ioi_mem_nhds hut)
    obtain ⟨tf, ⟨htfD, htft⟩, htfs, htfb⟩ := frequently_exists hb (Ioi_mem_nhds hsft)
    obtain ⟨s, tt, h1, h2⟩ := ih tf htft
    refine ⟨fun i => Nat.casesOn i sf s, fun i => Nat.casesOn i tf tt, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hsfD, htfD, hsfu, htfs.le, htft, hsfa, htfb⟩
      | succ i =>
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 i (by omega)
        exact ⟨a1, a2, (hsfu.trans htfs).trans a3, a4, a5, a6, a7⟩
    · intro i hi
      cases i with
      | zero => exact (h1 0 (by omega)).2.2.1
      | succ i => exact h2 i (by omega)

/-- a real-time chain inside `[0,N]` gives a grid chain at some level -/
lemma hasChain_of_rchain {φ : ℝ≥0 → ℝ} {a b : ℝ} {K N : ℕ} {lo hi : ℝ≥0} (hhi : hi ≤ N)
    (h : RChain φ a b K lo hi) : ∃ M, HasChain φ a b K M N := by
  obtain ⟨s, t, h1, h2⟩ := h
  have hev : ∀ i : Fin K, ∀ᶠ M in atTop, s i ∈ Dyl M ∧ t i ∈ Dyl M := by
    intro i
    obtain ⟨M1, hM1⟩ := mem_iUnion.1 (h1 i i.2).1
    obtain ⟨M2, hM2⟩ := mem_iUnion.1 (h1 i i.2).2.1
    exact eventually_atTop.2 ⟨max M1 M2, fun M hM =>
      ⟨Dyl_mono ((le_max_left _ _).trans hM) hM1, Dyl_mono ((le_max_right _ _).trans hM) hM2⟩⟩
  obtain ⟨M, hM⟩ := (eventually_all.2 hev).exists
  choose ks hks using fun i : Fin K => (hM i).1
  choose kt hkt using fun i : Fin K => (hM i).2
  refine ⟨M, ks, kt, fun i => ⟨?_, ?_, ?_, ?_⟩, fun i j hij => ?_⟩
  · rw [← dy_le_dy_iff M, hks, hkt]; exact (h1 i i.2).2.2.2.1
  · rw [← dy_le_iff, hkt]; exact ((h1 i i.2).2.2.2.2.1.trans_le hhi).le
  · rw [hks]; exact (h1 i i.2).2.2.2.2.2.1
  · rw [hkt]; exact (h1 i i.2).2.2.2.2.2.2
  · rw [← dy_lt_dy_iff M, hks, hkt]
    have := h2 i (by rw [hij]; exact j.2)
    rwa [show (i : ℕ) + 1 = j by exact hij] at this

/-- **one-sided limits** along dyadics, from boundedness and absence of long chains -/
theorem lim_of_noChain {φ : ℝ≥0 → ℝ} {N : ℕ} {B : ℝ} (hB : ∀ q ∈ Dy, q ≤ N → |φ q| ≤ B)
    (hnc : ∀ a b : ℚ, a < b → ∃ K, ∀ M, ¬ HasChain φ a b K M N) :
    (∀ t : ℝ≥0, t < N → ∃ l, Tendsto φ (𝓝[Dy ∩ Ioi t] t) (𝓝 l)) ∧
    (∀ t : ℝ≥0, 0 < t → t ≤ N → ∃ l, Tendsto φ (𝓝[Dy ∩ Iio t] t) (𝓝 l)) := by
  -- generic argument for a filter
  have key : ∀ (F : Filter ℝ≥0) [F.NeBot], (∀ᶠ q in F, |φ q| ≤ B) →
      (∀ a b : ℝ, a < b → (∃ᶠ q in F, φ q < a) → (∃ᶠ q in F, b < φ q) → ∀ K, ∃ M, HasChain φ a b K M N) →
      ∃ l, Tendsto φ F (𝓝 l) := by
    intro F _ hFB hch
    have hbu : IsBoundedUnder (· ≤ ·) F φ := ⟨B, by
      simp only [eventually_map]; exact hFB.mono fun q hq => (le_abs_self _).trans hq⟩
    have hbl : IsBoundedUnder (· ≥ ·) F φ := ⟨-B, by
      simp only [eventually_map]; exact hFB.mono fun q hq => by
        have := neg_abs_le (φ q); linarith⟩
    have hle : liminf φ F ≤ limsup φ F := liminf_le_limsup hbu hbl
    have heq : liminf φ F = limsup φ F := by
      refine le_antisymm hle (not_lt.1 fun hlt => ?_)
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
      have hfa : ∃ᶠ q in F, φ q < a := frequently_lt_of_liminf_lt hbu.isCoboundedUnder_flip ha1
      have hfb : ∃ᶠ q in F, (b : ℝ) < φ q := frequently_lt_of_lt_limsup hbl.isCoboundedUnder_flip hb2
      obtain ⟨K, hK⟩ := hnc a b (by exact_mod_cast hb1)
      obtain ⟨M, hM⟩ := hch a b (by exact_mod_cast hb1) hfa hfb K
      exact hK M hM
    exact ⟨limsup φ F, tendsto_of_liminf_eq_limsup heq rfl hbu hbl⟩
  constructor
  · intro t htN
    refine key _ ?_ ?_
    · have h1 : ∀ᶠ (q : ℝ≥0) in 𝓝[Dy ∩ Ioi t] t, q ∈ Dy ∩ Ioi t := self_mem_nhdsWithin
      have h2 : ∀ᶠ (q : ℝ≥0) in 𝓝[Dy ∩ Ioi t] t, q < N := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN)
      exact (h1.and h2).mono fun q hq => hB q hq.1.1 hq.2.le
    · intro a b hab hfa hfb K
      exact hasChain_of_rchain le_rfl (rchain_right hfa hfb K N htN)
  · intro t ht0 htN
    haveI : Fact (0 < t) := ⟨ht0⟩
    refine key _ ?_ ?_
    · have h1 : ∀ᶠ (q : ℝ≥0) in 𝓝[Dy ∩ Iio t] t, q ∈ Dy ∩ Iio t := self_mem_nhdsWithin
      exact h1.mono fun q hq => hB q hq.1 (hq.2.le.trans htN)
    · intro a b hab hfa hfb K
      exact hasChain_of_rchain htN (rchain_left hfa hfb K 0 ht0)

end LevyRC

end

/-! ## Module Path -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace LevyRC

variable {E : Type*} [MetricSpace E] [Nonempty E]

/-- the right-limit regularization of a path along the dyadics -/
noncomputable def rreg (x : ℝ≥0 → E) (t : ℝ≥0) : E := limUnder (𝓝[Dy ∩ Ioi t] t) x

lemma tendsto_rreg {x : ℝ≥0 → E} (hr : ∀ t, ∃ l, Tendsto x (𝓝[Dy ∩ Ioi t] t) (𝓝 l)) (t : ℝ≥0) :
    Tendsto x (𝓝[Dy ∩ Ioi t] t) (𝓝 (rreg x t)) := by
  obtain ⟨l, hl⟩ := hr t
  exact tendsto_nhds_limUnder ⟨l, hl⟩

/-- from an eventual statement along `Dy ∩ S` to a metric ball statement -/
lemma ball_of_eventually {S : Set ℝ≥0} {t : ℝ≥0} {p : ℝ≥0 → Prop}
    (h : ∀ᶠ q in 𝓝[Dy ∩ S] t, p q) : ∃ δ > 0, ∀ q, dist q t < δ → q ∈ Dy → q ∈ S → p q := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun q hq hD hS => h hq ⟨hD, hS⟩⟩

theorem cadlag_rreg {x : ℝ≥0 → E} (hr : ∀ t, ∃ l, Tendsto x (𝓝[Dy ∩ Ioi t] t) (𝓝 l))
    (hl : ∀ t, 0 < t → ∃ l, Tendsto x (𝓝[Dy ∩ Iio t] t) (𝓝 l)) :
    (∀ t, ContinuousWithinAt (rreg x) (Ici t) t) ∧
      (∀ t, 0 < t → ∃ l, Tendsto (rreg x) (𝓝[<] t) (𝓝 l)) := by
  constructor
  · intro t
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h1 := (tendsto_rreg hr t).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨δ, hδ, hb⟩ := ball_of_eventually h1
    refine ⟨δ, hδ, fun s hs hst => ?_⟩
    rcases eq_or_lt_of_le (show t ≤ s from hs) with rfl | hts
    · simp [hε]
    · have hev : ∀ᶠ q in 𝓝[Dy ∩ Ioi s] s, dist (x q) (rreg x t) < ε / 2 := by
        have hb1 : ∀ᶠ q in 𝓝[Dy ∩ Ioi s] s, q ∈ Dy ∩ Ioi s := self_mem_nhdsWithin
        have hb2 : ∀ᶠ q in 𝓝[Dy ∩ Ioi s] s, dist q t < δ :=
          mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using hst))
        exact (hb1.and hb2).mono fun q ⟨⟨hD, hq⟩, hd⟩ =>
          hb q hd hD (lt_trans hts hq)
      have := le_of_tendsto ((tendsto_rreg hr s).dist tendsto_const_nhds) (hev.mono fun q hq => hq.le)
      linarith
  · intro t ht
    obtain ⟨L, hL⟩ := hl t ht
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have h1 := hL.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨δ, hδ, hb⟩ := ball_of_eventually h1
    refine ⟨δ, hδ, fun s hs hst => ?_⟩
    have hs' : s < t := hs
    have hev : ∀ᶠ q in 𝓝[Dy ∩ Ioi s] s, dist (x q) L < ε / 2 := by
      have hb1 : ∀ᶠ q in 𝓝[Dy ∩ Ioi s] s, q ∈ Dy ∩ Ioi s := self_mem_nhdsWithin
      have hb2 : ∀ᶠ q in 𝓝[Dy ∩ Ioi s] s, dist q t < δ :=
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using hst))
      have hb3 : ∀ᶠ q in 𝓝[Dy ∩ Ioi s] s, q < t :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs')
      exact ((hb1.and hb2).and hb3).mono fun q ⟨⟨⟨hD, _⟩, hd⟩, hqt⟩ => hb q hd hD hqt
    have := le_of_tendsto ((tendsto_rreg hr s).dist tendsto_const_nhds) (hev.mono fun q hq => hq.le)
    linarith

end LevyRC

end

/-! ## Module NE -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set Finset
open scoped NNReal ENNReal Topology

namespace LevyRC

lemma ae_le_of_setIntegral_le_sub {α : Type*} {m m0 : MeasurableSpace α} (hm : m ≤ m0)
    {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (h : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ ≤ ∫ x in s, g x ∂μ) : f ≤ᵐ[μ] g := by
  have hfi' : Integrable f (μ.trim hm) := hfi.trim hm hf
  have hgi' : Integrable g (μ.trim hm) := hgi.trim hm hg
  have h2 : f ≤ᵐ[μ.trim hm] g := ae_le_of_forall_setIntegral_le hfi' hgi'
    (fun s hs _ => by rw [← setIntegral_trim hm hf hs, ← setIntegral_trim hm hg hs]; exact h s hs)
  exact ae_le_of_ae_le_trim h2

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- total variation of the generator along the path -/
noncomputable def TV (G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (w : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..(T : ℝ), |G (u.toNNReal, X u.toNNReal w)|

lemma abs_PI_le_TV {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hG : Measurable G) {C : ℝ} (hGC : ∀ z, |G z| ≤ C)
    {s T : ℝ≥0} (hsT : s ≤ T) (w : Ω) : |PI G X s T w| ≤ TV G X T w := by
  have hm : Measurable (fun u : ℝ => G (u.toNNReal, X u.toNNReal w)) := by
    have := (measurable_path hX hG).comp (measurable_id.prodMk (measurable_const (a := w)))
    simpa [Function.comp_def] using this
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => G (u.toNNReal, X u.toNNReal w)) volume a b :=
    fun a b => by
      rw [intervalIntegrable_iff]
      refine Measure.integrableOn_of_bounded (M := C) (by
        rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hm.aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hGC _)
  unfold PI TV
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hsT' : (s : ℝ) ≤ T := by exact_mod_cast hsT
  calc |∫ u in (s : ℝ)..(T : ℝ), G (u.toNNReal, X u.toNNReal w)|
      ≤ ∫ u in (s : ℝ)..(T : ℝ), |G (u.toNNReal, X u.toNNReal w)| :=
        intervalIntegral.abs_integral_le_integral_abs hsT'
    _ ≤ ∫ u in (0 : ℝ)..(T : ℝ), |G (u.toNNReal, X u.toNNReal w)| := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := (s : ℝ))
          ((hii 0 s).abs) ((hii s T).abs)]
        have : 0 ≤ ∫ u in (0 : ℝ)..(s : ℝ), |G (u.toNNReal, X u.toNNReal w)| :=
          intervalIntegral.integral_nonneg hs0 fun u _ => abs_nonneg _
        linarith

lemma measurable_TV {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hG : Measurable G) (T : ℝ≥0) :
    Measurable (TV G X T) := by
  have : TV G X T = PI (fun z => |G z|) X 0 T := by
    funext w; unfold TV PI; simp
  rw [this]; exact measurable_PI hX hG.abs 0 T

lemma TV_le {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C : ℝ} (hGC : ∀ z, |G z| ≤ C) (T : ℝ≥0) (w : Ω) : |TV G X T w| ≤ C * T := by
  have : TV G X T w = PI (fun z => |G z|) X 0 T w := by simp [TV, PI]
  rw [this]
  have := abs_PI_le (fun z => |G z|) X (M := C) (fun z => by rw [abs_abs]; exact hGC z)
    (zero_le (a := T)) w
  rwa [NNReal.coe_zero, sub_zero] at this

/-- **Non-explosion estimate** for a cutoff `χ` (with `0 ≤ χ ≤ 1`) on one grid level. -/
theorem prob_exit_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hχ : Continuous χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hG : Measurable G) {C : ℝ} (hGC : ∀ z, |G z| ≤ C) (hmp : MPf P X χ G) (m N : ℕ) :
    P.real {w | ∃ k ≤ N * 2 ^ m, χ (X (dy m k) w) ≤ 0} ≤
      ∫ w, (1 - χ (X N w)) ∂P + ∫ w, TV G X N w ∂P := by
  set K := N * 2 ^ m
  have hTK : dy m K = (N : ℝ≥0) := by
    unfold dy; simp only [K]; push_cast; field_simp
  have hχB : ∀ x, |χ x| ≤ 1 := fun x => by rw [abs_le]; constructor <;> linarith [hχ01 x]
  set Z : ℕ → Ω → ℝ := fun k w => 1 - χ (X (dy m k) w)
  have hZm : ∀ k, Measurable (Z k) := fun k =>
    measurable_const.sub (hχ.measurable.comp (measurable_eval' hX _))
  have hZi : ∀ k, Integrable (Z k) P := fun k =>
    Integrable.of_bound (hZm k).aestronglyMeasurable 1 (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> simp only [Z] <;> linarith [hχ01 (X (dy m k) w)])
  have hTVm := measurable_TV hX hG (N : ℝ≥0)
  have hTVi : Integrable (TV G X N) P :=
    Integrable.of_bound hTVm.aestronglyMeasurable (C * N) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact TV_le hGC _ w)
  set F := gridFil hX m
  set g : Ω → ℝ := fun w => Z K w + TV G X N w
  have hgi : Integrable g P := (hZi K).add hTVi
  set Q : ℕ → Ω → ℝ := fun k => P[g | F k]
  have hQ : Martingale Q F P := martingale_condExp g F P
  -- step 1: Z_k ≤ Q_k a.s.
  have hle : ∀ k ≤ K, Z k ≤ᵐ[P] Q k := by
    intro k hk
    have hst : dy m k ≤ dy m K := dy_mono m hk
    refine ae_le_of_setIntegral_le_sub (F.le k) ?_ stronglyMeasurable_condExp (hZi k)
      integrable_condExp (fun A hA => ?_)
    · exact (measurable_const.sub (hχ.measurable.comp (measurable_Fil X (le_refl (dy m k))))).stronglyMeasurable
    · rw [setIntegral_condExp (F.le k) hgi hA]
      have h0 := setIntegral_mpInc (P := P) hX hχ hG hχB hGC hmp hst A hA
      have hAm : MeasurableSet A := F.le k A hA
      have hint' := integrable_mpInc (P := P) hX hχ hG hχB hGC hst
      have hPIi : Integrable (PI G X (dy m k) (dy m K)) P :=
        Integrable.of_bound (measurable_PI hX hG _ _).aestronglyMeasurable (C * ((dy m K : ℝ) - dy m k))
          (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact abs_PI_le G X hGC hst w)
      have e : ∀ w, Z k w = g w + mpInc χ G X (dy m k) (dy m K) w +
          (PI G X (dy m k) (dy m K) w - TV G X N w) := by
        intro w; simp only [Z, g, mpInc]; rw [hTK]; ring
      have hPT : ∀ w, PI G X (dy m k) (dy m K) w - TV G X N w ≤ 0 := by
        intro w
        have := abs_PI_le_TV hX hG hGC (s := dy m k) (T := (N : ℝ≥0)) (by rw [← hTK]; exact hst) w
        rw [hTK]
        have := le_abs_self (PI G X (dy m k) (N : ℝ≥0) w)
        linarith
      calc ∫ w in A, Z k w ∂P
          = ∫ w in A, (g w + mpInc χ G X (dy m k) (dy m K) w +
              (PI G X (dy m k) (dy m K) w - TV G X N w)) ∂P := setIntegral_congr_fun hAm (fun w _ => e w)
        _ = ∫ w in A, g w ∂P + ∫ w in A, mpInc χ G X (dy m k) (dy m K) w ∂P +
              ∫ w in A, (PI G X (dy m k) (dy m K) w - TV G X N w) ∂P := by
            rw [integral_add (f := fun w => g w + mpInc χ G X (dy m k) (dy m K) w)
              (g := fun w => PI G X (dy m k) (dy m K) w - TV G X N w)
              (hgi.add hint').integrableOn (hPIi.sub hTVi).integrableOn,
              integral_add (f := g) (g := mpInc χ G X (dy m k) (dy m K)) hgi.integrableOn hint'.integrableOn]
        _ ≤ ∫ w in A, g w ∂P := by
            rw [h0, add_zero]
            have : ∫ w in A, (PI G X (dy m k) (dy m K) w - TV G X N w) ∂P ≤ 0 :=
              setIntegral_nonpos hAm fun w _ => hPT w
            linarith
  have hle' : ∀ᵐ w ∂P, ∀ k ∈ range (K + 1), Z k w ≤ Q k w := by
    rw [Filter.eventually_all_finset]
    intro k hk; exact hle k (by simpa [Nat.lt_succ_iff] using hk)
  -- step 2: maximal inequality
  have hsub := hQ.submartingale.pos
  have hmax := maximal_ineq hsub (fun k w => posPart_nonneg _) (ε := 1) K
  set S := {w | ((1 : ℝ≥0) : ℝ) ≤ (range (K + 1)).sup' nonempty_range_add_one fun k => (Q⁺) k w}
  have hS : S ⊆ univ := subset_univ _
  have hsubset : {w | ∃ k ≤ K, χ (X (dy m k) w) ≤ 0} ≤ᵐ[P] S := by
    filter_upwards [hle'] with w hw hmem
    obtain ⟨k, hk, hχk⟩ := hmem
    show ((1 : ℝ≥0) : ℝ) ≤ _
    have hkr : k ∈ range (K + 1) := by simpa [Nat.lt_succ_iff] using hk
    refine le_trans ?_ (Finset.le_sup' (fun k => (Q⁺) k w) hkr)
    have := hw k hkr
    simp only [Z] at this
    simp only [Pi.posPart_apply, NNReal.coe_one]
    exact le_trans (by linarith) (le_trans this (le_posPart _))
  have hPS : P.real {w | ∃ k ≤ K, χ (X (dy m k) w) ≤ 0} ≤ P.real S :=
    by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsubset)
  have hint_pos : ∫ w in S, (Q⁺) K w ∂P ≤ ∫ w, g w ∂P := by
    calc ∫ w in S, (Q⁺) K w ∂P ≤ ∫ w, (Q⁺) K w ∂P :=
          setIntegral_le_integral (hsub.integrable K) (ae_of_all _ fun w => posPart_nonneg _)
      _ ≤ ∫ w, |Q K w| ∂P := integral_mono (hsub.integrable K) (hQ.integrable K).abs
          (fun w => by simp only [Pi.posPart_apply]; rw [posPart_def]; exact max_le (le_abs_self _) (abs_nonneg _))
      _ ≤ ∫ w, |g w| ∂P := integral_abs_condExp_le g
      _ = ∫ w, g w ∂P := by
          refine integral_congr_ae (ae_of_all _ fun w => abs_of_nonneg ?_)
          simp only [g, Z]
          obtain ⟨_, _⟩ := hχ01 (X (dy m K) w)
          have : 0 ≤ TV G X N w := intervalIntegral.integral_nonneg (by positivity) fun u _ => abs_nonneg _
          linarith
  have hPS' : P.real S ≤ ∫ w, g w ∂P := by
    have h1 : (1 : ℝ≥0∞) * P S ≤ ENNReal.ofReal (∫ w in S, (Q⁺) K w ∂P) := by
      simpa [S] using hmax
    rw [one_mul] at h1
    have h2 := h1.trans (ENNReal.ofReal_le_ofReal hint_pos)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun w => by
      simp only [g, Z, Pi.zero_apply]
      obtain ⟨_, _⟩ := hχ01 (X (dy m K) w)
      have : 0 ≤ TV G X N w := intervalIntegral.integral_nonneg (by positivity) fun u _ => abs_nonneg _
      linarith) h2
  have hg_eq : ∫ w, g w ∂P = ∫ w, (1 - χ (X N w)) ∂P + ∫ w, TV G X N w ∂P := by
    rw [integral_add (hZi K) hTVi]
    simp only [Z, hTK]
  linarith

end LevyRC

end

/-! ## Module Cut -/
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

/-! ## Module AS -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace LevyRC

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma chi_zero {R : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * ((R : ℝ) + 1) ≤ ‖x‖) : chi R x = 0 := by
  by_contra hne
  have hm : ((R : ℝ) + 1)⁻¹ • x ∈ Function.support (bmp d) := hne
  rw [ContDiffBump.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (cR_pos R)] at hm
  have : ((R : ℝ) + 1)⁻¹ * ‖x‖ < 2 := hm
  rw [inv_mul_lt_iff₀ (by positivity)] at this
  linarith

/-- the bad event is null if it is covered by monotone unions of uniformly small events -/
lemma measure_le_of_cover {P : Measure Ω} {S : Set Ω} {E : ℕ → ℕ → Set Ω} {ε : ℕ → ℝ}
    (hcov : ∀ R, S ⊆ ⋃ m, E R m) (hmono : ∀ R, Monotone (E R))
    (hle : ∀ R m, P (E R m) ≤ ENNReal.ofReal (ε R)) (hε : Tendsto ε atTop (𝓝 0)) : P S = 0 := by
  have h1 : ∀ R, P S ≤ ENNReal.ofReal (ε R) := fun R =>
    (measure_mono (hcov R)).trans (le_of_tendsto' (tendsto_measure_iUnion_atTop (hmono R)) (hle R))
  have h2 : Tendsto (fun R => ENNReal.ofReal (ε R)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp hε
    rw [ENNReal.ofReal_zero] at this; exact this
  exact le_antisymm (ge_of_tendsto' h2 h1) bot_le

section
variable {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

theorem ae_noChain (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B)
    {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hG : Measurable G) {C : ℝ} (hGC : ∀ z, |G z| ≤ C)
    (hmp : MPf P X f G) (a b : ℚ) (hab : a < b) (N : ℕ) :
    ∀ᵐ ω ∂P, ∃ K, ∀ M, ¬ HasChain (fun q => f (X q ω) + C * q) a b K M N := by
  rw [ae_iff]
  have habr : (a : ℝ) < b := by exact_mod_cast hab
  refine measure_le_of_cover (E := fun K M => {ω | HasChain (fun q => f (X q ω) + C * q) a b (K + 1) M N})
    (ε := fun K => (B + |C| * (N + 1) + |(a : ℝ)|) / ((b : ℝ) - a) / (K + 1)) (fun K => ?_) (fun K => monotone_nat_of_le_succ fun M ω h => by simp only [mem_setOf_eq] at h ⊢; exact h.mono)
    (fun K M => ?_) ?_
  · intro ω hω
    push Not at hω
    obtain ⟨M, hM⟩ := hω (K + 1)
    exact mem_iUnion.2 ⟨M, hM⟩
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have := prob_hasChain_le hX hf hG hfB hGC hmp habr (K := K + 1) (Nat.succ_pos _) M N
    refine this.trans (le_of_eq ?_)
    rw [div_div]; push_cast; rfl
  · have : Tendsto (fun K : ℕ => (B + |C| * (N + 1) + |(a : ℝ)|) / ((b : ℝ) - a) * (1 / ((K : ℝ) + 1)))
        atTop (𝓝 ((B + |C| * (N + 1) + |(a : ℝ)|) / ((b : ℝ) - a) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at this
    exact this.congr fun K => (div_eq_mul_one_div _ _).symm

/-- the cutoff error tends to zero -/
lemma eps_tendsto (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {L : ℕ → ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hLm : ∀ R, Measurable (L R)) {C : ℝ}
    (hLC : ∀ R z, |L R z| ≤ C) (hLt : ∀ z, Tendsto (fun R => L R z) atTop (𝓝 0)) (N : ℕ) :
    Tendsto (fun R : ℕ => ∫ w, (1 - chi R (X N w)) ∂P + ∫ w, TV (L R) X N w ∂P) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℕ => ∫ w, (1 - chi R (X N w)) ∂P) atTop (𝓝 (∫ w, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun R => (measurable_const.sub ((chi_cd R).continuous.measurable.comp
        (measurable_eval' hX _))).aestronglyMeasurable) (integrable_const _) (fun R => ae_of_all _ fun w => ?_)
      (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [chi_nonneg R (X N w), chi_le_one R (X N w)]
    · simpa using (chi_tendsto (X N w)).const_sub 1
  have h2 : Tendsto (fun R : ℕ => ∫ w, TV (L R) X N w ∂P) atTop (𝓝 (∫ w, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C * N)
      (fun R => (measurable_TV hX (hLm R) _).aestronglyMeasurable) (integrable_const _)
      (fun R => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs]; exact TV_le (hLC R) _ w
    · unfold TV
      have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (a := (0 : ℝ)) (b := ((N : ℝ≥0) : ℝ)) (l := atTop)
        (F := fun (R : ℕ) (u : ℝ) => |L R (u.toNNReal, X u.toNNReal w)|) (f := fun _ => 0)
        (fun _ => C) (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun R => ae_of_all _ fun u _ => ?_)
        intervalIntegrable_const (ae_of_all _ fun u _ => ?_)
      · simpa using this
      · have := (measurable_path hX (hLm R)).comp (measurable_id.prodMk (measurable_const (a := w)))
        exact (this.abs).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs]; exact hLC R _
      · simpa using (hLt (u.toNNReal, X u.toNNReal w)).abs
  simpa using h1.add h2

theorem ae_nonexpl (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {L : ℕ → ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hLm : ∀ R, Measurable (L R)) {C : ℝ}
    (hLC : ∀ R z, |L R z| ≤ C) (hLt : ∀ z, Tendsto (fun R => L R z) atTop (𝓝 0))
    (hmp : ∀ R, MPf P X (chi R) (L R)) (N : ℕ) :
    ∀ᵐ ω ∂P, ∃ R : ℕ, ∀ q ∈ Dy, q ≤ N → ‖X q ω‖ < 2 * ((R : ℝ) + 1) := by
  rw [ae_iff]
  refine measure_le_of_cover (E := fun R m => {w | ∃ k ≤ N * 2 ^ m, chi R (X (dy m k) w) ≤ 0})
    (ε := fun R => ∫ w, (1 - chi R (X N w)) ∂P + ∫ w, TV (L R) X N w ∂P) (fun R => ?_)
    (fun R => monotone_nat_of_le_succ fun m w ⟨k, hk, hk'⟩ => ⟨2 * k, ?_, ?_⟩) (fun R m => ?_)
    (eps_tendsto hX hLm hLC hLt N)
  · intro ω hω
    push Not at hω
    obtain ⟨q, hq, hqN, hqR⟩ := hω R
    obtain ⟨M, hM⟩ := mem_iUnion.1 hq
    obtain ⟨k, rfl⟩ := hM
    refine mem_iUnion.2 ⟨M, k, (dy_le_iff M k N).1 hqN, ?_⟩
    rw [chi_zero hqR]
  · rw [pow_succ]; nlinarith
  · rw [dy_two_mul]; exact hk'
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLb : ∀ x, |chi (d := d) R x| ≤ 1 := fun x => by
      rw [abs_le]; constructor <;> linarith [chi_nonneg R x, chi_le_one R x]
    exact prob_exit_le hX (chi_cd R).continuous (fun x => ⟨chi_nonneg R x, chi_le_one R x⟩) (hLm R)
      (hLC R) (hmp R) m N
end

end LevyRC

end

/-! ## Module SM -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace LevyRC

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

lemma intb {f : Ω → ℝ} (hm : Measurable f) {c : ℝ} (hb : ∀ w, |f w| ≤ c) : Integrable f P :=
  Integrable.of_bound hm.aestronglyMeasurable c (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb w)

/-- **Second-moment bound** for increments of `g(X)`. -/
theorem sq_incr_le (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) {B : ℝ} (hgB : ∀ x, |g x| ≤ B)
    {G1 G2 : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hG1 : Measurable G1) (hG2 : Measurable G2)
    {C1 C2 : ℝ} (hC1 : ∀ z, |G1 z| ≤ C1) (hC2 : ∀ z, |G2 z| ≤ C2)
    (hmp1 : MPf P X g G1) (hmp2 : MPf P X (fun x => g x ^ 2) G2) {t q : ℝ≥0} (htq : t ≤ q) :
    ∫ w, (g (X q w) - g (X t w)) ^ 2 ∂P ≤ (C2 + 2 * B * C1) * ((q : ℝ) - t) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hgB 0)
  have hg2c : Continuous (fun x => g x ^ 2) := hg.pow 2
  have hg2B : ∀ x, |g x ^ 2| ≤ B ^ 2 := fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgB x) 2
  -- the two martingale identities
  have I2 : ∫ w, mpInc (fun x => g x ^ 2) G2 X t q w ∂P = 0 := by
    have := hmp2 t q htq 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    simpa [mpInc] using this
  let hb : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * B)
    (fun x y => by
      rw [Real.dist_eq]
      have := abs_sub (g x) (g y)
      have := hgB x; have := hgB y
      show |g x - g y| ≤ 2 * B
      linarith)
  have I1 : ∫ w, mpInc g G1 X t q w * g (X t w) ∂P = 0 := by
    have := hmp1 t q htq 1 (fun _ => t) (fun _ => le_rfl) (fun _ => hb)
    simpa [mpInc, hb] using this
  -- integrability
  have hm2 := measurable_mpInc hX hg2c hG2 t q
  have hm1 := measurable_mpInc hX hg hG1 t q
  have hgt : Measurable (fun w => g (X t w)) := hg.measurable.comp (measurable_eval' hX t)
  have i2 : Integrable (mpInc (fun x => g x ^ 2) G2 X t q) P := integrable_mpInc hX hg2c hG2 hg2B hC2 htq
  have i1 : Integrable (fun w => mpInc g G1 X t q w * g (X t w)) P :=
    intb (hm1.mul hgt) (c := (B + B + C1 * (q - t)) * B) fun w => by
      have hh := abs_mpInc_le (X := X) hgB hC1 htq w
      rw [abs_mul]; exact mul_le_mul hh (hgB _) (abs_nonneg _) ((abs_nonneg _).trans hh)
  have hP1 := measurable_PI hX hG1 t q
  have hP2 := measurable_PI hX hG2 t q
  have i3 : Integrable (fun w => PI G2 X t q w - 2 * (PI G1 X t q w * g (X t w))) P :=
    intb (hP2.sub (measurable_const.mul (hP1.mul hgt))) (c := C2 * (q - t) + 2 * (C1 * (q - t) * B))
      fun w => by
        refine (abs_sub _ _).trans (add_le_add (abs_PI_le G2 X hC2 htq w) ?_)
        rw [abs_mul, abs_two, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_PI_le G1 X hC1 htq w) (hgB _) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_PI_le G1 X hC1 htq w))) zero_le_two
  have e : (fun w => (g (X q w) - g (X t w)) ^ 2) = fun w =>
      (mpInc (fun x => g x ^ 2) G2 X t q w - 2 * (mpInc g G1 X t q w * g (X t w))) +
        (PI G2 X t q w - 2 * (PI G1 X t q w * g (X t w))) := by
    funext w; simp only [mpInc]; ring
  rw [e, integral_add (f := fun w => mpInc (fun x => g x ^ 2) G2 X t q w - 2 * (mpInc g G1 X t q w * g (X t w)))
    (i2.sub (i1.const_mul 2)) i3,
    integral_sub (f := mpInc (fun x => g x ^ 2) G2 X t q) (g := fun w => 2 * (mpInc g G1 X t q w * g (X t w)))
      i2 (i1.const_mul 2), integral_const_mul, I1, I2]
  simp only [mul_zero, sub_zero, zero_add]
  have hqt : (0 : ℝ) ≤ q - t := sub_nonneg.2 (by exact_mod_cast htq)
  calc ∫ w, (PI G2 X t q w - 2 * (PI G1 X t q w * g (X t w))) ∂P
      ≤ ∫ w, ((C2 + 2 * B * C1) * ((q : ℝ) - t)) ∂P := by
        refine integral_mono i3 (integrable_const _) fun w => ?_
        have h1 := abs_PI_le G2 X hC2 htq w
        have h2 := abs_PI_le G1 X hC1 htq w
        have h3 : |PI G1 X t q w * g (X t w)| ≤ C1 * (q - t) * B := by
          rw [abs_mul]; exact mul_le_mul h2 (hgB _) (abs_nonneg _) ((abs_nonneg _).trans h2)
        have h4 := le_abs_self (PI G2 X t q w)
        have h5 := neg_abs_le (PI G1 X t q w * g (X t w))
        dsimp only
        nlinarith
    _ = (C2 + 2 * B * C1) * ((q : ℝ) - t) := by simp

end LevyRC

end

/-! ## Module Reg -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace LevyRC

variable {d : ℕ}

/-- the truncated coordinate functions `χ_R(y) y_i` -/
noncomputable def fam (R : ℕ) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) : ℝ := chi R y * y i

lemma fam_cd (R : ℕ) (i : Fin d) : ContDiff ℝ ∞ (fam (d := d) R i) :=
  (chi_cd R).mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

lemma fam_cs (R : ℕ) (i : Fin d) : HasCompactSupport (fam (d := d) R i) :=
  (chi_cs R).mul_right

lemma fam_eq {R : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ R + 1) (i : Fin d) : fam R i y = y i := by
  unfold fam; rw [chi_one hy, one_mul]

lemma coord_lim {α : Type*} {F : Filter α} {x : α → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, ∃ l, Tendsto (fun q => x q i) F (𝓝 l)) : ∃ l, Tendsto x F (𝓝 l) := by
  choose l hl using h
  refine ⟨WithLp.toLp 2 l, ?_⟩
  have h1 : Tendsto (fun q => WithLp.ofLp (x q)) F (𝓝 l) := tendsto_pi_nhds.2 hl
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto l).comp h1

lemma coord_of {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {R N : ℕ}
    (hR : ∀ q ∈ Dy, q ≤ N → ‖x q‖ ≤ R + 1) {F : Filter ℝ≥0} {t : ℝ≥0} (hF : F ≤ 𝓝 t)
    (hFev : ∀ᶠ q in F, q ∈ Dy ∧ q ≤ N) (i : Fin d) (C l : ℝ)
    (hl : Tendsto (fun q => fam R i (x q) + C * q) F (𝓝 l)) :
    Tendsto (fun q => x q i) F (𝓝 (l - C * t)) := by
  have h1 : Tendsto (fun q : ℝ≥0 => fam R i (x q) + C * q - C * q) F (𝓝 (l - C * t)) :=
    hl.sub (tendsto_const_nhds.mul ((NNReal.continuous_coe.tendsto t).mono_left hF))
  refine h1.congr' ?_
  filter_upwards [hFev] with q hq
  rw [fam_eq (hR q hq.1 hq.2)]; ring

theorem path_lims {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hbd : ∀ N : ℕ, ∃ R : ℕ, ∀ q ∈ Dy, q ≤ N → ‖x q‖ < 2 * ((R : ℝ) + 1))
    (Cc Bc : ℕ → Fin d → ℝ) (hB : ∀ R i y, |fam R i y| ≤ Bc R i)
    (hnc : ∀ R i (a b : ℚ), a < b → ∀ N : ℕ, ∃ K, ∀ M,
      ¬ HasChain (fun q => fam R i (x q) + Cc R i * q) a b K M N) :
    (∀ t, ∃ l, Tendsto x (𝓝[Dy ∩ Ioi t] t) (𝓝 l)) ∧
      (∀ t, 0 < t → ∃ l, Tendsto x (𝓝[Dy ∩ Iio t] t) (𝓝 l)) := by
  have key : ∀ t : ℝ≥0, ∃ N : ℕ, t < N ∧ ∃ R' : ℕ, (∀ q ∈ Dy, q ≤ N → ‖x q‖ ≤ R' + 1) ∧
      ∀ i, (∀ t' : ℝ≥0, t' < N → ∃ l, Tendsto (fun q => fam R' i (x q) + Cc R' i * q) (𝓝[Dy ∩ Ioi t'] t') (𝓝 l)) ∧
        (∀ t' : ℝ≥0, 0 < t' → t' ≤ N → ∃ l,
          Tendsto (fun q => fam R' i (x q) + Cc R' i * q) (𝓝[Dy ∩ Iio t'] t') (𝓝 l)) := by
    intro t
    refine ⟨⌈(t : ℝ)⌉₊ + 1, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe]; push_cast
      linarith [Nat.le_ceil (t : ℝ)]
    obtain ⟨R, hR⟩ := hbd (⌈(t : ℝ)⌉₊ + 1)
    refine ⟨2 * R + 1, fun q hq hqN => ?_, fun i => ?_⟩
    · have := hR q hq hqN; push_cast; linarith
    · refine lim_of_noChain (B := Bc (2 * R + 1) i + |Cc (2 * R + 1) i| * ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ))
        (fun q _ hqN => ?_) (fun a b hab => hnc _ i a b hab _)
      refine (abs_add_le _ _).trans (add_le_add (hB _ _ _) ?_)
      rw [abs_mul, NNReal.abs_eq]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact_mod_cast hqN
  constructor
  · intro t
    obtain ⟨N, htN, R', hR', hlim⟩ := key t
    refine coord_lim fun i => ?_
    obtain ⟨l, hl⟩ := (hlim i).1 t htN
    refine ⟨_, coord_of hR' nhdsWithin_le_nhds ?_ i _ _ hl⟩
    have h1 : ∀ᶠ q in 𝓝[Dy ∩ Ioi t] t, q ∈ Dy ∩ Ioi t := self_mem_nhdsWithin
    have h2 : ∀ᶠ q in 𝓝[Dy ∩ Ioi t] t, q < (N : ℝ≥0) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN)
    filter_upwards [h1, h2] with q hq hq2 using ⟨hq.1, hq2.le⟩
  · intro t ht
    obtain ⟨N, htN, R', hR', hlim⟩ := key t
    refine coord_lim fun i => ?_
    obtain ⟨l, hl⟩ := (hlim i).2 t ht htN.le
    refine ⟨_, coord_of hR' nhdsWithin_le_nhds ?_ i _ _ hl⟩
    have h1 : ∀ᶠ q in 𝓝[Dy ∩ Iio t] t, q ∈ Dy ∩ Iio t := self_mem_nhdsWithin
    filter_upwards [h1] with q hq using ⟨hq.1, (hq.2.trans htN).le⟩

end LevyRC

end

/-! ## Module Mod -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace LevyRC

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem exists_mod {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (hLm : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → Measurable (L f))
    (hLb : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → ∃ C, ∀ z, |L f z| ≤ C)
    (hmp : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → MPf P X f (L f))
    (hchiC : ∃ C, ∀ (R : ℕ) z, |L (chi R) z| ≤ C)
    (hchiT : ∀ z, Tendsto (fun R : ℕ => L (chi R) z) atTop (𝓝 0)) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), Measurable (fun z : ℝ≥0 × Ω => Y z.1 z.2) ∧
      (∀ w t, ContinuousWithinAt (fun s => Y s w) (Ici t) t) ∧
      (∀ w t, 0 < t → ∃ l, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 l)) ∧
      ∀ t, X t =ᵐ[P] Y t := by
  classical
  choose Cc hCc using fun R (i : Fin d) => hLb _ (fam_cd R i) (fam_cs R i)
  have hBf : ∀ R (i : Fin d), ∃ B, ∀ y, |fam R i y| ≤ B := fun R i => by
    obtain ⟨B, hB⟩ := (fam_cs R i).exists_bound_of_continuous (fam_cd R i).continuous
    exact ⟨B, fun y => by rw [← Real.norm_eq_abs]; exact hB y⟩
  choose Bc hBc using hBf
  obtain ⟨Cχ, hCχ⟩ := hchiC
  have hA : ∀ᵐ w ∂P, ∀ N : ℕ, ∃ R : ℕ, ∀ q ∈ Dy, q ≤ N → ‖X q w‖ < 2 * ((R : ℝ) + 1) :=
    ae_all_iff.2 fun N => ae_nonexpl hX (fun R => hLm _ (chi_cd R) (chi_cs R)) hCχ hchiT
      (fun R => hmp _ (chi_cd R) (chi_cs R)) N
  have hBev : ∀ᵐ w ∂P, ∀ R (i : Fin d) (a b : ℚ), a < b → ∀ N : ℕ, ∃ K, ∀ M,
      ¬ HasChain (fun q => fam R i (X q w) + Cc R i * q) a b K M N := by
    refine ae_all_iff.2 fun R => ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a < b
    · filter_upwards [ae_all_iff.2 fun N => ae_noChain hX (fam_cd R i).continuous (hBc R i)
        (hLm _ (fam_cd R i) (fam_cs R i)) (hCc R i) (hmp _ (fam_cd R i) (fam_cs R i)) a b hab N]
        with w hw _ using hw
    · exact ae_of_all _ fun w h => absurd h hab
  set Good := {w | (∀ N : ℕ, ∃ R : ℕ, ∀ q ∈ Dy, q ≤ N → ‖X q w‖ < 2 * ((R : ℝ) + 1)) ∧
    ∀ R (i : Fin d) (a b : ℚ), a < b → ∀ N : ℕ, ∃ K, ∀ M,
      ¬ HasChain (fun q => fam R i (X q w) + Cc R i * q) a b K M N} with hGood_def
  have hGood : ∀ᵐ w ∂P, w ∈ Good := hA.and hBev
  set Gm := (toMeasurable P Goodᶜ)ᶜ with hGm_def
  have hGmm : MeasurableSet Gm := (measurableSet_toMeasurable _ _).compl
  have hGmG : Gm ⊆ Good := fun w hw => by
    by_contra h; exact hw (subset_toMeasurable _ _ h)
  have hGm : ∀ᵐ w ∂P, w ∈ Gm := by
    rw [ae_iff]
    have : {a | ¬ a ∈ Gm} = toMeasurable P Goodᶜ := by ext; simp [Gm]
    rw [this, measure_toMeasurable]; exact ae_iff.1 hGood
  have hlims : ∀ w ∈ Gm, (∀ t, ∃ l, Tendsto (fun q => X q w) (𝓝[Dy ∩ Ioi t] t) (𝓝 l)) ∧
      (∀ t, 0 < t → ∃ l, Tendsto (fun q => X q w) (𝓝[Dy ∩ Iio t] t) (𝓝 l)) := fun w hw =>
    path_lims (hGmG hw).1 Cc Bc hBc (hGmG hw).2
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), ∀ t w,
      Y t w = if w ∈ Gm then rreg (fun q => X q w) t else 0 := ⟨_, fun _ _ => rfl⟩
  have hcad : ∀ w, (∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t) ∧
      (∀ t, 0 < t → ∃ l, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 l)) := by
    intro w
    by_cases hw : w ∈ Gm
    · have e : (fun s => Y s w) = rreg (fun q => X q w) := funext fun s => (hYd s w).trans (if_pos hw)
      rw [e]; exact cadlag_rreg (hlims w hw).1 (hlims w hw).2
    · have e : (fun s => Y s w) = fun _ => 0 := funext fun s => (hYd s w).trans (if_neg hw)
      rw [e]; exact ⟨fun t => continuousWithinAt_const, fun t _ => ⟨0, tendsto_const_nhds⟩⟩
  have happr : ∀ t w, w ∈ Gm → Tendsto (fun n => X (qr n t) w) atTop (𝓝 (Y t w)) := by
    intro t w hw
    rw [hYd, if_pos hw]
    exact (tendsto_rreg (hlims w hw).1 t).comp (tendsto_qr t)
  have happr' : ∀ t w, Tendsto (fun n => if w ∈ Gm then X (qr n t) w else 0) atTop (𝓝 (Y t w)) := by
    intro t w
    by_cases hw : w ∈ Gm
    · simp only [hw, if_true]; exact happr t w hw
    · simp only [hw, if_false]; rw [hYd, if_neg hw]; exact tendsto_const_nhds
  have hYm : ∀ t, Measurable (Y t) := fun t =>
    measurable_of_tendsto_metrizable (fun n => Measurable.ite hGmm (measurable_eval' hX _) measurable_const)
      (tendsto_pi_nhds.2 (happr' t))
  have hYj : Measurable (fun z : ℝ≥0 × Ω => Y z.1 z.2) := by
    have hn : ∀ n : ℕ, Measurable (fun z : ℝ≥0 × Ω => Y (qr n z.1) z.2) := by
      intro n
      have h1 : Measurable (fun p : Ω × ℕ => Y (dy n (p.2 + 1)) p.1) :=
        measurable_from_prod_countable_left fun k => by exact hYm (dy n (k + 1))
      have h2 : Measurable (fun z : ℝ≥0 × Ω => (z.2, ⌊(z.1 : ℝ) * 2 ^ n⌋₊)) := by fun_prop
      exact h1.comp h2
    refine measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun z => ?_)
    have hc := (hcad z.2).1 z.1
    have hq : Tendsto (fun n => qr n z.1) atTop (𝓝[Ici z.1] z.1) :=
      (tendsto_qr z.1).mono_right (nhdsWithin_mono _ fun q hq => mem_Ici.2 (le_of_lt hq.2))
    exact hc.tendsto.comp hq
  refine ⟨Y, hYj, fun w t => (hcad w).1 t, fun w t ht => (hcad w).2 t ht, fun t => ?_⟩
  -- a.s. equality
  have hfam : ∀ R (i : Fin d), ∀ᵐ w ∂P, fam R i (Y t w) = fam R i (X t w) := by
    intro R i
    have hg := fam_cd (d := d) R i
    have hgc := fam_cs (d := d) R i
    have hg2 : ContDiff ℝ ∞ (fun x => fam R i x ^ 2) := hg.pow 2
    have hg2c : HasCompactSupport (fun x => fam R i x ^ 2) :=
      hgc.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
    obtain ⟨C2, hC2⟩ := hLb _ hg2 hg2c
    have hsq : ∀ q, t ≤ q → ∫ w, (fam R i (X q w) - fam R i (X t w)) ^ 2 ∂P ≤
        (C2 + 2 * Bc R i * Cc R i) * ((q : ℝ) - t) := fun q htq =>
      sq_incr_le hX hg.continuous (hBc R i) (hLm _ hg hgc) (hLm _ hg2 hg2c) (hCc R i) hC2
        (hmp _ hg hgc) (hmp _ hg2 hg2c) htq
    have hgm : Measurable (fam (d := d) R i) := hg.continuous.measurable
    have hdiff : ∀ a b : EuclideanSpace ℝ (Fin d), (fam R i a - fam R i b) ^ 2 ≤ (2 * Bc R i) ^ 2 := by
      intro a b
      have h1 := hBc R i a; have h2 := hBc R i b
      rw [← sq_abs]
      have : |fam R i a - fam R i b| ≤ 2 * Bc R i := (abs_sub _ _).trans (by linarith)
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hF : Tendsto (fun n => ∫ w, (fam R i (X (qr n t) w) - fam R i (X t w)) ^ 2 ∂P) atTop
        (𝓝 (∫ w, (fam R i (Y t w) - fam R i (X t w)) ^ 2 ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * Bc R i) ^ 2)
        (fun n => (((hgm.comp (measurable_eval' hX _)).sub (hgm.comp (measurable_eval' hX _))).pow_const 2).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun w => ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdiff _ _
      · filter_upwards [hGm] with w hw
        exact (((hg.continuous.tendsto _).comp (happr t w hw)).sub_const _).pow 2
    have hup : Tendsto (fun n : ℕ => (C2 + 2 * Bc R i * Cc R i) * ((qr n t : ℝ) - t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ((qr n t : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
        (NNReal.continuous_coe.tendsto t).comp ((tendsto_qr t).mono_right nhdsWithin_le_nhds)
      have := (h1.sub_const (t : ℝ)).const_mul (C2 + 2 * Bc R i * Cc R i)
      simpa using this
    have hle : ∫ w, (fam R i (Y t w) - fam R i (X t w)) ^ 2 ∂P ≤ 0 :=
      le_of_tendsto_of_tendsto' hF hup fun n => hsq _ (lt_qr n t).le
    have h0 := le_antisymm hle (integral_nonneg fun w => sq_nonneg _)
    have hint : Integrable (fun w => (fam R i (Y t w) - fam R i (X t w)) ^ 2) P :=
      intb (((hgm.comp (hYm t)).sub (hgm.comp (measurable_eval' hX _))).pow_const 2)
        (c := (2 * Bc R i) ^ 2) fun w => by rw [abs_of_nonneg (sq_nonneg _)]; exact hdiff _ _
    rw [integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) hint] at h0
    filter_upwards [h0] with w hw
    have : (fam R i (Y t w) - fam R i (X t w)) ^ 2 = 0 := hw
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  have hall : ∀ᵐ w ∂P, ∀ R (i : Fin d), fam R i (Y t w) = fam R i (X t w) :=
    ae_all_iff.2 fun R => ae_all_iff.2 fun i => hfam R i
  filter_upwards [hall] with w hw
  have h1 : ‖X t w‖ ≤ (⌈‖X t w‖ + ‖Y t w‖⌉₊ : ℝ) + 1 := by
    have := Nat.le_ceil (‖X t w‖ + ‖Y t w‖); linarith [norm_nonneg (Y t w)]
  have h2 : ‖Y t w‖ ≤ (⌈‖X t w‖ + ‖Y t w‖⌉₊ : ℝ) + 1 := by
    have := Nat.le_ceil (‖X t w‖ + ‖Y t w‖); linarith [norm_nonneg (X t w)]
  ext i
  have := hw ⌈‖X t w‖ + ‖Y t w‖⌉₊ i
  rw [fam_eq h1, fam_eq h2] at this
  exact this.symm

end LevyRC

end

/-! ## Module Final -/
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace LevyRC

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma mp_transfer
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : Measurable (fun z : ℝ≥0 × Ω => Y z.1 z.2)) (hXY : ∀ t, X t =ᵐ[P] Y t)
    (hMP : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X) :
    EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P Y := by
  obtain ⟨hX, hmap, hmp⟩ := hMP
  refine ⟨hY, (Measure.map_congr (hXY 0)).symm.trans hmap, fun f hf hfc s t hst n r hr h => ?_⟩
  rw [← hmp f hf hfc s t hst n r hr h]
  have h1 : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hmeas : MeasurableSet {p : ℝ × Ω | Y p.1.toNNReal p.2 = X p.1.toNNReal p.2} :=
    measurableSet_eq_fun (hY.comp h1) (hX.comp h1)
  have htime : ∀ᵐ w ∂P, ∀ᵐ u ∂(volume : Measure ℝ), Y u.toNNReal w = X u.toNNReal w :=
    (Measure.ae_ae_comm hmeas).1 (ae_of_all _ fun u => (hXY u.toNNReal).symm)
  have hr' : ∀ᵐ w ∂P, ∀ i, Y (r i) w = X (r i) w := ae_all_iff.2 fun i => (hXY (r i)).symm
  refine integral_congr_ae ?_
  filter_upwards [htime, hr', hXY s, hXY t] with w hw hw' hs ht
  rw [← hs, ← ht]
  have e : ∫ u in (s : ℝ)..(t : ℝ), EthierKurtz.levyTypeOperator a b ν f u.toNNReal (Y u.toNNReal w) =
      ∫ u in (s : ℝ)..(t : ℝ), EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X u.toNNReal w) :=
    intervalIntegral.integral_congr_ae (by filter_upwards [hw] with u hu _ using by rw [hu])
  rw [e]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hw' i]

theorem main_rc (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hMP : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => Y s w) (Set.Ici t) t) ∧
      (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 l)) ∧
      (∀ t, X t =ᵐ[P] Y t) ∧
      EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P Y := by
  have hX := hMP.1
  obtain ⟨Y, hY, hr, hl, hXY⟩ := exists_mod hX (Lop a b ν)
    (fun f hf hfc => measurable_Lop ha.measurable hb hbounded hfinite hsetwise hf)
    (fun f hf hfc => by
      obtain ⟨C, -, hC⟩ := Lop_bound hbounded hfinite hsetwise hf hfc
      exact ⟨C, hC⟩)
    (fun f hf hfc s t hst n r hr h => hMP.2.2 f hf hfc s t hst n r hr h)
    (Lop_chi_bound hbounded hfinite hsetwise) (Lop_chi_tendsto hfinite)
  exact ⟨Y, hr, hl, hXY, mp_transfer hY hXY hMP⟩

end LevyRC

theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X →
          ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => Y s w) (Set.Ici t) t) ∧
            (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 l)) ∧
            (∀ t, X t =ᵐ[P] Y t) ∧
            EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P Y := by
  intro Ω m P hP X hMP
  exact LevyRC.main_rc d a b ν ha hb hbounded hfinite hsetwise μ P X hMP

end
