-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:28:14.054497+00:00
-- url     : https://prove2.me/submissions/22224b08-ef95-4c05-a0a2-34397c255c98

import Definitions.hex_7a.hex_67.Def_QuantumSepPoly_Frobenius_Gaussian

open MeasureTheory ProbabilityTheory

open QuantumSepPoly.Frobenius

namespace L23

/-- real moments of the standard Gaussian -/
noncomputable def mom (k : ℕ) : ℝ := ∫ x, x ^ k ∂(gaussianReal 0 1)

lemma integrable_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have h : MemLp id (k : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have h2 := h.integrable_norm_pow'
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall (fun x => ?_))
  simp [norm_pow]

lemma mgf_eq : mgf id (gaussianReal 0 1) = fun t => Real.exp (t ^ 2 / 2) := by
  rw [mgf_id_gaussianReal]; funext t; simp

lemma mom_eq_deriv (k : ℕ) : mom k = iteratedDeriv k (fun t => Real.exp (t ^ 2 / 2)) 0 := by
  rw [← mgf_eq, iteratedDeriv_mgf_zero]
  · rfl
  · simp [integrableExpSet_id_gaussianReal]

lemma hasDerivAt_e (t : ℝ) : HasDerivAt (fun t => Real.exp (t ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    exact this.congr_deriv (by norm_num)
  have := h1.exp
  convert this using 1; ring

lemma deriv_pe (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * Real.exp (t ^ 2 / 2)) = fun t => (p' t + p t * t) * Real.exp (t ^ 2 / 2) := by
  funext t
  have := (hp t).mul (hasDerivAt_e t)
  rw [show (fun t => p t * Real.exp (t ^ 2 / 2)) = p * (fun t => Real.exp (t ^ 2 / 2)) from rfl,
    this.deriv]
  ring

lemma f1 : deriv (fun t => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) := by
  funext t; exact (hasDerivAt_e t).deriv

lemma f2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) = fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_pe (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)]
  funext t; ring

lemma f3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
    fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_pe (fun t => 1 + t ^ 2) (fun t => 2 * t) (fun t => by
    have := ((hasDerivAt_pow 2 t).const_add 1); exact this.congr_deriv (by norm_num))]
  funext t; ring

lemma f4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_pe (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2) (fun t => by
    have := ((hasDerivAt_id t).const_mul 3).add (hasDerivAt_pow 3 t)
    exact this.congr_deriv (by norm_num))]
  funext t; ring

lemma mom0 : mom 0 = 1 := by simp [mom]
lemma mom1 : mom 1 = 0 := by
  rw [mom_eq_deriv, iteratedDeriv_one, f1]; simp
lemma mom2 : mom 2 = 1 := by
  rw [mom_eq_deriv, iteratedDeriv_succ', iteratedDeriv_one, f1, f2]; simp
lemma mom3 : mom 3 = 0 := by
  rw [mom_eq_deriv, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, f1, f2, f3]; simp
lemma mom4 : mom 4 = 3 := by
  rw [mom_eq_deriv, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one,
    f1, f2, f3, f4]; simp


variable {d : ℕ}

abbrev ι (d : ℕ) := Fin d × Bool

lemma integrable_cpow (k : ℕ) : Integrable (fun x : ℝ => ((x : ℂ)) ^ k) (gaussianReal 0 1) := by
  have := (integrable_pow k).ofReal (𝕜 := ℂ)
  simpa [Complex.ofReal_pow] using this

lemma integral_cpow (k : ℕ) : ∫ x : ℝ, ((x : ℂ)) ^ k ∂(gaussianReal 0 1) = (mom k : ℂ) := by
  rw [show (fun x : ℝ => ((x : ℂ)) ^ k) = fun x : ℝ => (((x ^ k : ℝ)) : ℂ) by funext x; push_cast; rfl]
  rw [integral_complex_ofReal]; rfl

lemma integral_mono (n : ι d → ℕ) :
    ∫ x, ∏ m, ((x m : ℂ)) ^ (n m) ∂(realGaussian d) = ∏ m, (mom (n m) : ℂ) := by
  unfold realGaussian
  rw [integral_fintype_prod_eq_prod (fun m (y : ℝ) => ((y : ℂ)) ^ (n m))]
  exact Finset.prod_congr rfl (fun m _ => integral_cpow (n m))

lemma integrable_mono (n : ι d → ℕ) :
    Integrable (fun x : ι d → ℝ => ∏ m, ((x m : ℂ)) ^ (n m)) (realGaussian d) := by
  unfold realGaussian
  exact Integrable.fintype_prod (f := fun m (y : ℝ) => ((y : ℂ)) ^ (n m)) (fun m => integrable_cpow _)

/-- the indicator exponent -/
def ind (a m : ι d) : ℕ := if a = m then 1 else 0

lemma prod_ind (x : ι d → ℝ) (a : ι d) : ∏ m, ((x m : ℂ)) ^ (ind a m) = (x a : ℂ) := by
  have : ∀ m, ((x m : ℂ)) ^ (ind a m) = if a = m then (x m : ℂ) else 1 := by
    intro m; unfold ind; split_ifs <;> simp
  simp only [this, Finset.prod_ite_eq, Finset.mem_univ, if_true]

lemma mono4 (x : ι d → ℝ) (a b c e : ι d) :
    (x a : ℂ) * x b * x c * x e =
      ∏ m, ((x m : ℂ)) ^ (ind a m + ind b m + ind c m + ind e m) := by
  simp only [pow_add, Finset.prod_mul_distrib, prod_ind]

lemma mono2 (x : ι d → ℝ) (a b : ι d) :
    (x a : ℂ) * x b = ∏ m, ((x m : ℂ)) ^ (ind a m + ind b m) := by
  simp only [pow_add, Finset.prod_mul_distrib, prod_ind]

lemma integrable4 (a b c e : ι d) :
    Integrable (fun x : ι d → ℝ => (x a : ℂ) * x b * x c * x e) (realGaussian d) := by
  simp only [mono4]; exact integrable_mono _

lemma integrable2 (a b : ι d) :
    Integrable (fun x : ι d → ℝ => (x a : ℂ) * x b) (realGaussian d) := by
  simp only [mono2]; exact integrable_mono _

lemma isserlis2 (a b : ι d) :
    ∫ x, (x a : ℂ) * x b ∂(realGaussian d) = if a = b then 1 else 0 := by
  simp only [mono2]
  rw [integral_mono]
  by_cases hab : a = b
  · subst hab
    rw [Finset.prod_eq_single a]
    · simp [ind, mom2]
    · intro m _ hm; simp [ind, Ne.symm hm, mom0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hab]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [ind, hab, Ne.symm hab, mom1]


lemma isserlis4 (a b c e : ι d) :
    ∫ x, (x a : ℂ) * x b * x c * x e ∂(realGaussian d) =
      (if a = b then 1 else 0) * (if c = e then 1 else 0) +
      (if a = c then 1 else 0) * (if b = e then 1 else 0) +
      (if a = e then 1 else 0) * (if b = c then 1 else 0) := by
  simp only [mono4]
  rw [integral_mono]
  have h0 : ∀ m0 : ι d, mom (ind a m0 + ind b m0 + ind c m0 + ind e m0) = 0 →
      ∏ m, (mom (ind a m + ind b m + ind c m + ind e m) : ℂ) = 0 := by
    intro m0 hm0
    apply Finset.prod_eq_zero (Finset.mem_univ m0)
    rw [hm0]; simp
  have h1 : (∀ m : ι d, mom (ind a m + ind b m + ind c m + ind e m) = 1) →
      ∏ m, (mom (ind a m + ind b m + ind c m + ind e m) : ℂ) = 1 := by
    intro hm
    apply Finset.prod_eq_one
    intro m _; rw [hm m]; simp
  by_cases hab : a = b
  · subst hab
    by_cases hce : c = e
    · subst hce
      by_cases hac : a = c
      · subst hac
        rw [Finset.prod_eq_single a]
        · simp [ind, mom4]; norm_num
        · intro m _ hm; simp [ind, Ne.symm hm, mom0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [h1]
        · simp [hac]
        · intro m
          by_cases ham : a = m
          · subst ham; simp [ind, hac, Ne.symm hac, mom2]
          · by_cases hcm : c = m
            · subst hcm; simp [ind, ham, mom2]
            · simp [ind, ham, hcm, mom0]
    · by_cases hac : a = c
      · subst hac
        rw [h0 a (by simp [ind, hce, Ne.symm hce, mom3])]
        simp [hce]
      · rw [h0 c (by simp [ind, hac, Ne.symm hac, hce, Ne.symm hce, mom1])]
        simp [hac, hce]
  · by_cases hac : a = c
    · subst hac
      by_cases hbe : b = e
      · subst hbe
        rw [h1]
        · simp [hab]
        · intro m
          by_cases ham : a = m
          · subst ham; simp [ind, hab, Ne.symm hab, mom2]
          · by_cases hbm : b = m
            · subst hbm; simp [ind, ham, mom2]
            · simp [ind, ham, hbm, mom0]
      · rw [h0 b (by simp [ind, hab, Ne.symm hab, hbe, Ne.symm hbe, mom1])]
        simp [hab, hbe, Ne.symm hab]
    · by_cases hae : a = e
      · subst hae
        by_cases hbc : b = c
        · subst hbc
          rw [h1]
          · simp [hab]
          · intro m
            by_cases ham : a = m
            · subst ham; simp [ind, hab, Ne.symm hab, mom2]
            · by_cases hbm : b = m
              · subst hbm; simp [ind, ham, mom2]
              · simp [ind, ham, hbm, mom0]
        · rw [h0 b (by simp [ind, hab, Ne.symm hab, hbc, Ne.symm hbc, mom1])]
          simp [hab, hac, hbc]
      · rw [h0 a (by simp [ind, hab, hac, hae, Ne.symm hab, Ne.symm hac, Ne.symm hae, mom1])]
        simp [hab, hac, hae]


/-- the complex structure constants -/
def cc (b : Bool) : ℂ := if b then Complex.I else 1

lemma sinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma cg_expand2 (x : ι d → ℝ) (i j : Fin d) :
    star (complexGaussian x i) * complexGaussian x j =
      ∑ b1 : Bool, ∑ b2 : Bool, (1 / 2 : ℂ) * (star (cc b1) * cc b2) *
        ((x (i, b1) : ℂ) * x (j, b2)) := by
  unfold complexGaussian
  simp only [Fintype.sum_bool, cc, if_true, Bool.false_eq_true, if_false, div_eq_mul_inv,
    star_mul', star_add, star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_one]
  linear_combination (((x (i, false) : ℂ) - Complex.I * x (i, true)) *
    ((x (j, false) : ℂ) + Complex.I * x (j, true))) * sinv2

lemma cg_expand4 (x : ι d → ℝ) (i j k l : Fin d) :
    star (complexGaussian x i) * complexGaussian x j * complexGaussian x k *
        star (complexGaussian x l) =
      ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
        (1 / 4 : ℂ) * (star (cc b1) * cc b2 * cc b3 * star (cc b4)) *
          ((x (i, b1) : ℂ) * x (j, b2) * x (k, b3) * x (l, b4)) := by
  have h4 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 4 := by
    rw [sinv2, mul_assoc, sinv2]; norm_num
  unfold complexGaussian
  simp only [Fintype.sum_bool, cc, if_true, Bool.false_eq_true, if_false, div_eq_mul_inv,
    star_mul', star_add, star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_one]
  linear_combination (((x (i, false) : ℂ) - Complex.I * x (i, true)) *
    ((x (j, false) : ℂ) + Complex.I * x (j, true)) *
    ((x (k, false) : ℂ) + Complex.I * x (k, true)) *
    ((x (l, false) : ℂ) - Complex.I * x (l, true))) * h4


lemma int_sum2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α β : Type*} [Fintype α] [Fintype β]
    (F : α → β → Ω → ℂ) (hF : ∀ a b, Integrable (F a b) μ) :
    Integrable (fun x => ∑ a, ∑ b, F a b x) μ ∧
      ∫ x, ∑ a, ∑ b, F a b x ∂μ = ∑ a, ∑ b, ∫ x, F a b x ∂μ := by
  have h1 : ∀ a, Integrable (fun x => ∑ b, F a b x) μ := fun a =>
    integrable_finsetSum _ (fun b _ => hF a b)
  refine ⟨integrable_finsetSum _ (fun a _ => h1 a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => h1 a)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finsetSum _ (fun b _ => hF a b)]

lemma int_sum4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α β γ δ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → Ω → ℂ) (hF : ∀ a b c e, Integrable (F a b c e) μ) :
    Integrable (fun x => ∑ a, ∑ b, ∑ c, ∑ e, F a b c e x) μ ∧
      ∫ x, ∑ a, ∑ b, ∑ c, ∑ e, F a b c e x ∂μ = ∑ a, ∑ b, ∑ c, ∑ e, ∫ x, F a b c e x ∂μ := by
  have h2 : ∀ a b, Integrable (fun x => ∑ c, ∑ e, F a b c e x) μ ∧
      ∫ x, ∑ c, ∑ e, F a b c e x ∂μ = ∑ c, ∑ e, ∫ x, F a b c e x ∂μ :=
    fun a b => int_sum2 (F a b) (hF a b)
  have h := int_sum2 (fun a b x => ∑ c, ∑ e, F a b c e x) (fun a b => (h2 a b).1)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => (h2 a b).2))

lemma delta_prod (i j : Fin d) (b1 b2 : Bool) :
    (if ((i, b1) : ι d) = (j, b2) then (1 : ℂ) else 0) =
      (if i = j then 1 else 0) * (if b1 = b2 then 1 else 0) := by
  by_cases h1 : i = j <;> by_cases h2 : b1 = b2 <;> simp [h1, h2]

lemma C2 (i j : Fin d) :
    Integrable (fun x : ι d → ℝ => star (complexGaussian x i) * complexGaussian x j) (realGaussian d) ∧
    ∫ x, star (complexGaussian x i) * complexGaussian x j ∂(realGaussian d) =
      if i = j then 1 else 0 := by
  simp only [cg_expand2]
  have hF : ∀ b1 b2 : Bool, Integrable (fun x : ι d → ℝ => (1 / 2 : ℂ) * (star (cc b1) * cc b2) *
      ((x (i, b1) : ℂ) * x (j, b2))) (realGaussian d) :=
    fun b1 b2 => (integrable2 _ _).const_mul _
  have h := int_sum2 (fun b1 b2 (x : ι d → ℝ) => (1 / 2 : ℂ) * (star (cc b1) * cc b2) *
      ((x (i, b1) : ℂ) * x (j, b2))) hF
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp only [integral_const_mul, isserlis2, delta_prod]
  simp [Fintype.sum_bool, cc, Complex.conj_I]
  split_ifs <;> ring_nf

lemma C4 (i j k l : Fin d) :
    Integrable (fun x : ι d → ℝ => star (complexGaussian x i) * complexGaussian x j *
      complexGaussian x k * star (complexGaussian x l)) (realGaussian d) ∧
    ∫ x, star (complexGaussian x i) * complexGaussian x j * complexGaussian x k *
        star (complexGaussian x l) ∂(realGaussian d) =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  simp only [cg_expand4]
  have hF : ∀ b1 b2 b3 b4 : Bool, Integrable (fun x : ι d → ℝ =>
      (1 / 4 : ℂ) * (star (cc b1) * cc b2 * cc b3 * star (cc b4)) *
        ((x (i, b1) : ℂ) * x (j, b2) * x (k, b3) * x (l, b4))) (realGaussian d) :=
    fun b1 b2 b3 b4 => (integrable4 _ _ _ _).const_mul _
  have h := int_sum4 (fun b1 b2 b3 b4 (x : ι d → ℝ) =>
      (1 / 4 : ℂ) * (star (cc b1) * cc b2 * cc b3 * star (cc b4)) *
        ((x (i, b1) : ℂ) * x (j, b2) * x (k, b3) * x (l, b4))) hF
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp only [integral_const_mul, isserlis4, delta_prod]
  simp [Fintype.sum_bool, cc, Complex.conj_I]
  split_ifs <;> norm_num


lemma cg_expand2' (x : ι d → ℝ) (i j : Fin d) :
    complexGaussian x i * star (complexGaussian x j) =
      ∑ b1 : Bool, ∑ b2 : Bool, (1 / 2 : ℂ) * (cc b1 * star (cc b2)) *
        ((x (i, b1) : ℂ) * x (j, b2)) := by
  unfold complexGaussian
  simp only [Fintype.sum_bool, cc, if_true, Bool.false_eq_true, if_false, div_eq_mul_inv,
    star_mul', star_add, star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_one]
  linear_combination (((x (i, false) : ℂ) + Complex.I * x (i, true)) *
    ((x (j, false) : ℂ) - Complex.I * x (j, true))) * sinv2

lemma C2' (i j : Fin d) :
    Integrable (fun x : ι d → ℝ => complexGaussian x i * star (complexGaussian x j)) (realGaussian d) ∧
    ∫ x, complexGaussian x i * star (complexGaussian x j) ∂(realGaussian d) =
      if i = j then 1 else 0 := by
  simp only [cg_expand2']
  have hF : ∀ b1 b2 : Bool, Integrable (fun x : ι d → ℝ => (1 / 2 : ℂ) * (cc b1 * star (cc b2)) *
      ((x (i, b1) : ℂ) * x (j, b2))) (realGaussian d) :=
    fun b1 b2 => (integrable2 _ _).const_mul _
  have h := int_sum2 (fun b1 b2 (x : ι d → ℝ) => (1 / 2 : ℂ) * (cc b1 * star (cc b2)) *
      ((x (i, b1) : ℂ) * x (j, b2))) hF
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp only [integral_const_mul, isserlis2, delta_prod]
  simp [Fintype.sum_bool, cc, Complex.conj_I]
  split_ifs <;> ring_nf

instance : IsProbabilityMeasure (realGaussian d) := by
  unfold realGaussian; infer_instance

end L23

theorem solution (d : ℕ) (T : Op d) :
  let f := fun g : (Fin d × Bool) → ℝ =>
    ‖(∑ i, ∑ j, star (complexGaussian g i) * T i j * complexGaussian g j) - T.trace‖^2
  Integrable f (realGaussian d) ∧ ∫ g, f g ∂realGaussian d = (frob T)^2 := by
  intro f
  set τ := T.trace with hτ
  set μ := realGaussian d with hμ
  -- the three random quantities
  set W4 : ((Fin d × Bool) → ℝ) → ℂ := fun g => ∑ i, ∑ j, ∑ k, ∑ l,
    (T i j * star (T k l)) * (star (complexGaussian g i) * complexGaussian g j *
      complexGaussian g k * star (complexGaussian g l)) with hW4
  set W : ((Fin d × Bool) → ℝ) → ℂ := fun g => ∑ i, ∑ j,
    T i j * (star (complexGaussian g i) * complexGaussian g j) with hW
  set Wb : ((Fin d × Bool) → ℝ) → ℂ := fun g => ∑ k, ∑ l,
    star (T k l) * (complexGaussian g k * star (complexGaussian g l)) with hWb
  have hpt : ∀ g, f g = (W4 g - τ * Wb g - star τ * W g + τ * star τ).re := by
    intro g
    set Z := ∑ i, ∑ j, star (complexGaussian g i) * T i j * complexGaussian g j with hZ
    have hZW : Z = W g := by
      simp only [hZ, hW]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
    have hZb : star Z = Wb g := by
      simp only [hZ, hWb, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
    have hZZ : Z * star Z = W4 g := by
      rw [hZb]
      simp only [hZ, hWb, hW4]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun l _ => ?_)))
      ring
    show ‖Z - τ‖ ^ 2 = _
    have hn : ‖Z - τ‖ ^ 2 = ((Z - τ) * star (Z - τ)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hn]
    congr 1
    rw [star_sub, mul_sub, sub_mul, sub_mul, hZZ, hZb, hZW]
    ring
  -- integrability and integrals of the pieces
  have iW4 := L23.int_sum4 (fun i j k l (g : (Fin d × Bool) → ℝ) => (T i j * star (T k l)) *
      (star (complexGaussian g i) * complexGaussian g j * complexGaussian g k *
        star (complexGaussian g l))) (fun i j k l => (L23.C4 i j k l).1.const_mul _)
  have iW := L23.int_sum2 (fun i j (g : (Fin d × Bool) → ℝ) =>
      T i j * (star (complexGaussian g i) * complexGaussian g j)) (fun i j => (L23.C2 i j).1.const_mul _)
  have iWb := L23.int_sum2 (fun k l (g : (Fin d × Bool) → ℝ) =>
      star (T k l) * (complexGaussian g k * star (complexGaussian g l)))
      (fun k l => (L23.C2' k l).1.const_mul _)
  have hW4i : Integrable W4 μ := iW4.1
  have hWi : Integrable W μ := iW.1
  have hWbi : Integrable Wb μ := iWb.1
  have hFi : Integrable (fun g => W4 g - τ * Wb g - star τ * W g + τ * star τ) μ :=
    (((hW4i.sub (hWbi.const_mul τ)).sub (hWi.const_mul (star τ))).add (integrable_const _))
  have hfeq : f = fun g => (W4 g - τ * Wb g - star τ * W g + τ * star τ).re := funext hpt
  refine ⟨?_, ?_⟩
  · rw [hfeq]; exact hFi.re
  · have hre : ∫ g, (W4 g - τ * Wb g - star τ * W g + τ * star τ).re ∂μ =
        (∫ g, (W4 g - τ * Wb g - star τ * W g + τ * star τ) ∂μ).re := by
      have := Complex.reCLM.integral_comp_comm hFi
      simpa using this
    rw [hfeq, hre]
    have h1 : Integrable (fun g => W4 g - τ * Wb g) μ := hW4i.sub (hWbi.const_mul τ)
    have h2 : Integrable (fun g => W4 g - τ * Wb g - star τ * W g) μ := h1.sub (hWi.const_mul (star τ))
    have hsplit : ∫ g, (W4 g - τ * Wb g - star τ * W g + τ * star τ) ∂μ =
        ∫ g, W4 g ∂μ - τ * ∫ g, Wb g ∂μ - star τ * ∫ g, W g ∂μ + τ * star τ := by
      calc ∫ g, (W4 g - τ * Wb g - star τ * W g + τ * star τ) ∂μ
          = ∫ g, (W4 g - τ * Wb g - star τ * W g) ∂μ + ∫ g, τ * star τ ∂μ :=
            integral_add h2 (integrable_const _)
        _ = (∫ g, (W4 g - τ * Wb g) ∂μ - ∫ g, star τ * W g ∂μ) + ∫ g, τ * star τ ∂μ := by
            rw [integral_sub h1 (hWi.const_mul (star τ))]
        _ = ((∫ g, W4 g ∂μ - ∫ g, τ * Wb g ∂μ) - ∫ g, star τ * W g ∂μ) + ∫ g, τ * star τ ∂μ := by
            rw [integral_sub hW4i (hWbi.const_mul τ)]
        _ = _ := by
            rw [integral_const_mul, integral_const_mul, integral_const]
            simp
    rw [hsplit]
    have e4 : ∫ g, W4 g ∂μ = τ * star τ + ∑ i, ∑ j, T i j * star (T i j) := by
      rw [iW4.2]
      simp only [integral_const_mul, (L23.C4 _ _ _ _).2, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [hτ, Matrix.trace, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_eq_single i]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    have e1 : ∫ g, W g ∂μ = τ := by
      rw [iW.2]
      simp only [integral_const_mul, (L23.C2 _ _).2]
      rw [hτ, Matrix.trace]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e2 : ∫ g, Wb g ∂μ = star τ := by
      rw [iWb.2]
      simp only [integral_const_mul, (L23.C2' _ _).2]
      rw [hτ, Matrix.trace, star_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e4, e1, e2]
    have hfro : (frob T) ^ 2 = ∑ i, ∑ j, ‖T i j‖ ^ 2 := by
      unfold frob
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by positivity)))]
    rw [hfro]
    have : (τ * star τ + ∑ i, ∑ j, T i j * star (T i j) - τ * star τ - star τ * τ + τ * star τ) =
        ∑ i, ∑ j, T i j * star (T i j) := by ring
    rw [this, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
