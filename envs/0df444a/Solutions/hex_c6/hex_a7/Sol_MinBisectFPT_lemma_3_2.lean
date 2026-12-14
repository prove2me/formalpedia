-- Prove2me | solution 1 for MinBisectFPT.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:01:16.565485+00:00
-- url     : https://prove2.me/submissions/89cea93e-1f17-4e62-a253-db27634a74d7

import Mathlib
import Definitions.hex_9f.hex_fa.Def_MinBisectFPT_expN

open scoped Classical

namespace P2M_c6a71a5b

open Polynomial Finset

theorem Icc_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) : ∀ N : ℕ,
    ∑ s ∈ Icc 1 N, g s = ∑ t ∈ range N, g (t + 1)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_range_succ, Icc_range g N]

noncomputable def ellP (N : ℕ) : ℚ[X] :=
  ∑ t ∈ range N, C ((-1 : ℚ) ^ (t + 1 + 1) / ((t + 1 : ℕ) : ℚ)) * X ^ (t + 1)

noncomputable def expP (N : ℕ) : ℚ[X] :=
  ∑ r ∈ range (N + 1), C ((r.factorial : ℚ)⁻¹) * X ^ r

theorem aeval_ellP {A : Type} [CommRing A] [Algebra ℚ A] (N : ℕ) (f : A) :
    aeval f (ellP N) = MinBisectFPT.logN N f := by
  rw [MinBisectFPT.logN, Icc_range (fun r => ((-1 : ℚ) ^ (r + 1) / (r : ℚ)) • f ^ r) N]
  simp only [ellP, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

theorem aeval_P {A : Type} [CommRing A] [Algebra ℚ A] (N : ℕ) (f : A) :
    aeval f ((expP N).comp (ellP N)) = MinBisectFPT.expN N (MinBisectFPT.logN N f) := by
  rw [aeval_comp, aeval_ellP]
  simp only [expP, MinBisectFPT.expN, map_sum, map_mul, aeval_C, map_pow, aeval_X,
    Algebra.smul_def]

theorem deriv_ellP (N : ℕ) : derivative (ellP N) = ∑ t ∈ range N, (-X : ℚ[X]) ^ t := by
  simp only [ellP, derivative_sum, derivative_C_mul_X_pow]
  refine sum_congr rfl (fun t _ => ?_)
  have h : ((-1 : ℚ) ^ (t + 1 + 1) / ((t + 1 : ℕ) : ℚ)) * ((t + 1 : ℕ) : ℚ) = (-1) ^ t := by
    rw [div_mul_cancel₀ _ (by positivity)]; ring
  rw [h, Nat.add_sub_cancel, show (-X : ℚ[X]) ^ t = (-1) ^ t * X ^ t from neg_pow X t]
  simp

theorem one_add_X_mul_deriv_ellP (N : ℕ) : (1 + X) * derivative (ellP N) = 1 - (-X) ^ N := by
  rw [deriv_ellP, mul_comm, show (1 : ℚ[X]) + X = 1 - (-X) by ring, geom_sum_mul_neg]

theorem deriv_expP (N : ℕ) :
    derivative (expP N) = expP N - C ((N.factorial : ℚ)⁻¹) * X ^ N := by
  have key : ∀ r : ℕ, ((r + 1).factorial : ℚ)⁻¹ * ((r + 1 : ℕ) : ℚ) = (r.factorial : ℚ)⁻¹ := by
    intro r
    rw [Nat.factorial_succ, Nat.cast_mul]
    have : (r.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have hR : expP N - C ((N.factorial : ℚ)⁻¹) * X ^ N =
      ∑ r ∈ range N, C ((r.factorial : ℚ)⁻¹) * X ^ r := by
    rw [expP, sum_range_succ, add_sub_cancel_right]
  rw [hR, expP, derivative_sum, sum_range_succ']
  simp only [derivative_C_mul_X_pow, Nat.add_sub_cancel, key]
  simp

theorem coeff_X_mul_deriv (D : ℚ[X]) (k : ℕ) : (X * derivative D).coeff k = D.coeff k * k := by
  cases k with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem key_dvd (N : ℕ) : X ^ (N + 1) ∣ (expP N).comp (ellP N) - 1 - X := by
  have hXℓ : X ∣ ellP N := by
    unfold ellP
    apply Finset.dvd_sum
    intro t _
    exact Dvd.dvd.mul_left (dvd_pow_self X (Nat.succ_ne_zero t)) _
  have hP' : derivative ((expP N).comp (ellP N)) = derivative (ellP N) *
      ((expP N).comp (ellP N) - C ((N.factorial : ℚ)⁻¹) * (ellP N) ^ N) := by
    rw [derivative_comp, deriv_expP, sub_comp, mul_comp, C_comp, X_pow_comp]
  have hmain : X ^ N ∣ (1 + X) * derivative ((expP N).comp (ellP N) - 1 - X) -
      ((expP N).comp (ellP N) - 1 - X) := by
    have e : (1 + X) * derivative ((expP N).comp (ellP N) - 1 - X) -
        ((expP N).comp (ellP N) - 1 - X) =
        (1 + X) * derivative ((expP N).comp (ellP N)) - (expP N).comp (ellP N) := by
      simp only [derivative_sub, derivative_one, derivative_X]; ring
    rw [e, hP', ← mul_assoc, one_add_X_mul_deriv_ellP]
    have h1 : X ^ N ∣ (-X : ℚ[X]) ^ N := by rw [neg_pow]; exact dvd_mul_left _ _
    have h2 : X ^ N ∣ (ellP N) ^ N := pow_dvd_pow_of_dvd hXℓ N
    have e2 : (1 - (-X) ^ N) * ((expP N).comp (ellP N) - C ((N.factorial : ℚ)⁻¹) * (ellP N) ^ N)
        - (expP N).comp (ellP N) = -((-X) ^ N * (expP N).comp (ellP N)) -
        (1 - (-X) ^ N) * C ((N.factorial : ℚ)⁻¹) * (ellP N) ^ N := by ring
    rw [e2]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left h1 _)) (dvd_mul_of_dvd_right h2 _)
  have hrec : ∀ k < N, ((expP N).comp (ellP N) - 1 - X).coeff (k + 1) * ((k : ℚ) + 1) +
      ((expP N).comp (ellP N) - 1 - X).coeff k * k - ((expP N).comp (ellP N) - 1 - X).coeff k
      = 0 := by
    intro k hk
    have h := (X_pow_dvd_iff.mp hmain) k hk
    rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_derivative, coeff_X_mul_deriv] at h
    exact h
  have h0 : ((expP N).comp (ellP N) - 1 - X).coeff 0 = 0 := by
    rw [coeff_sub, coeff_sub, coeff_one_zero, coeff_X_zero, sub_zero, coeff_zero_eq_eval_zero,
      eval_comp]
    have hl : (ellP N).eval 0 = 0 := by simp [ellP, eval_finsetSum]
    rw [hl]
    simp only [expP, eval_finsetSum]
    rw [sum_range_succ']
    simp
  have hzero : ∀ k ≤ N, ((expP N).comp (ellP N) - 1 - X).coeff k = 0 := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have h := hrec k (by omega)
      rw [ih (by omega), zero_mul, add_zero, sub_zero] at h
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_right hk1
  exact X_pow_dvd_iff.mpr (fun d hd => hzero d (by omega))

theorem part1 {A : Type} [CommRing A] [Algebra ℚ A] (N : ℕ) (f : A) (hf : f ^ (N + 1) = 0) :
    MinBisectFPT.expN N (MinBisectFPT.logN N f) = 1 + f := by
  obtain ⟨Q, hQ⟩ := key_dvd N
  have h := congrArg (aeval f) hQ
  rw [map_sub, map_sub, aeval_P, map_one, aeval_X, map_mul, map_pow, aeval_X, hf, zero_mul] at h
  linear_combination h

theorem pow_zero_of_mem {A : Type} [CommRing A] (J : Ideal A) (N : ℕ) (hJ : J ^ (N + 1) = ⊥)
    (f : A) (hf : f ∈ J) : f ^ (N + 1) = 0 := by
  have h : f ^ (N + 1) ∈ J ^ (N + 1) := Ideal.pow_mem_pow hf (N + 1)
  rw [hJ, Ideal.mem_bot] at h
  exact h

theorem logN_mem {A : Type} [CommRing A] [Algebra ℚ A] (J : Ideal A) (N : ℕ) (f : A)
    (hf : f ∈ J) : MinBisectFPT.logN N f ∈ J := by
  unfold MinBisectFPT.logN
  refine J.sum_mem (fun r hr => ?_)
  have hr1 : r ≠ 0 := by simp only [Finset.mem_Icc] at hr; omega
  exact Submodule.smul_of_tower_mem J _ (J.pow_mem_of_mem hf r (Nat.pos_of_ne_zero hr1))

theorem expN_sub_one_mem {A : Type} [CommRing A] [Algebra ℚ A] (J : Ideal A) (N : ℕ) (f : A)
    (hf : f ∈ J) : MinBisectFPT.expN N f - 1 ∈ J := by
  unfold MinBisectFPT.expN
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  exact J.sum_mem (fun r _ =>
    Submodule.smul_of_tower_mem J _ (J.pow_mem_of_mem hf (r + 1) (Nat.succ_pos r)))

theorem map_logN {A A' : Type} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A']
    (N : ℕ) (h : A →+* A') (f : A) : h (MinBisectFPT.logN N f) = MinBisectFPT.logN N (h f) := by
  unfold MinBisectFPT.logN
  rw [map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_rat_smul, map_pow]

theorem stable {A : Type} [CommRing A] [Algebra ℚ A] (N N' : ℕ) (hN : N ≤ N') (f : A)
    (hf : f ^ (N + 1) = 0) :
    MinBisectFPT.expN N' f = MinBisectFPT.expN N f ∧
      MinBisectFPT.logN N' f = MinBisectFPT.logN N f := by
  constructor
  · unfold MinBisectFPT.expN
    refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun r hr hnot => ?_)).symm
    simp only [Finset.mem_range, not_lt] at hnot
    rw [pow_eq_zero_of_le hnot hf, smul_zero]
  · unfold MinBisectFPT.logN
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hN) (fun r hr hnot => ?_)).symm
    simp only [Finset.mem_Icc, not_and, not_le] at hr hnot
    have : N + 1 ≤ r := by have := hnot hr.1; omega
    rw [pow_eq_zero_of_le this hf, smul_zero]

theorem expN_eq_exp {A : Type} [CommRing A] [Algebra ℚ A] (N : ℕ) (a : A)
    (ha : a ^ (N + 1) = 0) : MinBisectFPT.expN N a = IsNilpotent.exp a := by
  rw [IsNilpotent.exp_eq_sum ha]
  rfl

theorem exp_eq_one_step {A : Type} [CommRing A] [Algebra ℚ A] (c : A)
    (hc : IsNilpotent.exp c = 1) (j : ℕ) (hj : c ^ (j + 2) = 0) : c ^ (j + 1) = 0 := by
  rw [IsNilpotent.exp_eq_sum hj, sum_range_succ', sum_range_succ'] at hc
  have h2 : c ^ j * ∑ r ∈ range j, ((r + 1 + 1).factorial : ℚ)⁻¹ • c ^ (r + 1 + 1) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [mul_smul_comm, ← pow_add, pow_eq_zero_of_le (by omega) hj, smul_zero]
  have h3 := congrArg (c ^ j * ·) hc
  simp only [mul_add, h2, zero_add, mul_one] at h3
  simp only [Nat.factorial, Nat.cast_one, inv_one, one_smul, pow_zero, mul_one,
    pow_one] at h3
  rw [← pow_succ] at h3
  linear_combination h3

theorem exp_eq_one {A : Type} [CommRing A] [Algebra ℚ A] (c : A)
    (hc : IsNilpotent.exp c = 1) : ∀ n : ℕ, c ^ (n + 1) = 0 → c = 0
  | 0, h => by simpa using h
  | n + 1, h => exp_eq_one c hc n (exp_eq_one_step c hc n h)

theorem part2 {A : Type} [CommRing A] [Algebra ℚ A] (J : Ideal A) (N : ℕ)
    (hJ : J ^ (N + 1) = ⊥) (f g : A) (hf : f ∈ J) (hg : g ∈ J) :
    MinBisectFPT.logN N ((1 + f) * (1 + g) - 1) = MinBisectFPT.logN N f + MinBisectFPT.logN N g := by
  have hnil : ∀ a ∈ J, a ^ (N + 1) = 0 := pow_zero_of_mem J N hJ
  have hu : (1 + f) * (1 + g) - 1 ∈ J := by
    have e : (1 + f) * (1 + g) - 1 = f + g + f * g := by ring
    rw [e]
    exact J.add_mem (J.add_mem hf hg) (J.mul_mem_left f hg)
  have ha := logN_mem J N _ hu
  have hLf := logN_mem J N f hf
  have hLg := logN_mem J N g hg
  have hb := J.add_mem hLf hLg
  have e1 : IsNilpotent.exp (MinBisectFPT.logN N ((1 + f) * (1 + g) - 1)) = (1 + f) * (1 + g) := by
    rw [← expN_eq_exp N _ (hnil _ ha), part1 N _ (hnil _ hu)]
    ring
  have e2 : IsNilpotent.exp (MinBisectFPT.logN N f + MinBisectFPT.logN N g) = (1 + f) * (1 + g) := by
    rw [IsNilpotent.exp_add_of_commute (Commute.all _ _) ⟨N + 1, hnil _ hLf⟩ ⟨N + 1, hnil _ hLg⟩,
      ← expN_eq_exp N _ (hnil _ hLf), ← expN_eq_exp N _ (hnil _ hLg), part1 N f (hnil f hf),
      part1 N g (hnil g hg)]
  have hsub := J.sub_mem ha hb
  have e3 : IsNilpotent.exp (MinBisectFPT.logN N ((1 + f) * (1 + g) - 1) -
      (MinBisectFPT.logN N f + MinBisectFPT.logN N g)) *
      IsNilpotent.exp (MinBisectFPT.logN N f + MinBisectFPT.logN N g) =
      IsNilpotent.exp (MinBisectFPT.logN N ((1 + f) * (1 + g) - 1)) := by
    rw [← IsNilpotent.exp_add_of_commute (Commute.all _ _) ⟨N + 1, hnil _ hsub⟩
      ⟨N + 1, hnil _ hb⟩, sub_add_cancel]
  have hunit : IsUnit ((1 + f) * (1 + g)) := e2 ▸ IsNilpotent.isUnit_exp ⟨N + 1, hnil _ hb⟩
  rw [e1, e2] at e3
  have e4 : IsNilpotent.exp (MinBisectFPT.logN N ((1 + f) * (1 + g) - 1) -
      (MinBisectFPT.logN N f + MinBisectFPT.logN N g)) = 1 := by
    have hcancel : ∀ x y : A, IsUnit y → x * y = y → x = 1 := by
      intro x y hy hxy
      obtain ⟨v, rfl⟩ := hy
      have := congrArg (· * (↑v⁻¹ : A)) hxy
      simpa [mul_assoc] using this
    exact hcancel _ _ hunit e3
  exact sub_eq_zero.mp (exp_eq_one _ e4 N (hnil _ hsub))

end P2M_c6a71a5b

open MinBisectFPT

/-- **Lemma 3.2.** Anand, Kipouridis, Węgrzycki, STOC 2027 submission (manuscript sha256 8db80a52…), Lemma 3.2, p.10, with the two statements before it on the page: `exp(f) − 1`
and `log(1 + f)` lie in `J`, and the series do not depend on `N`.

**Formalization Note** `A` is any commutative `ℚ`-algebra and `J` any ideal with `J^{N+1} = ⊥`.
`log(1 + f)` is `logN N f`, and `log((1 + f)(1 + g))` is `logN N ((1 + f) * (1 + g) - 1)`. -/
theorem solution {A A' : Type} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A']
    (J : Ideal A) (N : ℕ) (hJ : J ^ (N + 1) = ⊥) :
    (∀ f ∈ J, expN N (logN N f) = 1 + f) ∧
    (∀ f ∈ J, ∀ g ∈ J, logN N ((1 + f) * (1 + g) - 1) = logN N f + logN N g) ∧
    (∀ (h : A →+* A'), ∀ f ∈ J, h (logN N f) = logN N (h f)) ∧
    (∀ f ∈ J, expN N f - 1 ∈ J ∧ logN N f ∈ J) ∧
    ∀ f : A, f ^ (N + 1) = 0 → ∀ N', N ≤ N' → expN N' f = expN N f ∧ logN N' f = logN N f := by
  exact ⟨fun f hf => P2M_c6a71a5b.part1 N f (P2M_c6a71a5b.pow_zero_of_mem J N hJ f hf),
    fun f hf g hg => P2M_c6a71a5b.part2 J N hJ f g hf hg,
    fun h f _ => P2M_c6a71a5b.map_logN N h f,
    fun f hf => ⟨P2M_c6a71a5b.expN_sub_one_mem J N f hf, P2M_c6a71a5b.logN_mem J N f hf⟩,
    fun f hf N' hN' => P2M_c6a71a5b.stable N N' hN' f hf⟩
