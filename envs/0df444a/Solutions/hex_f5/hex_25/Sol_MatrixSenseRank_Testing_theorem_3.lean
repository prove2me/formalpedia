-- Prove2me | solution 1 for MatrixSenseRank.Testing.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:56:03.398964+00:00
-- url     : https://prove2.me/submissions/f41cf6f0-42ac-461a-a01a-5d83c2a95059

import Mathlib
import Definitions.hex_06.hex_1d.Def_MatrixSenseRank_Testing_Moments
import Definitions.hex_a4.hex_50.Def_MatrixSenseRank_Testing_Experiment
import Theorems.hex_e1.hex_5a.Thm_MatrixSenseRank_Testing_theorem_14
import Theorems.hex_93.hex_d1.Thm_MatrixSenseRank_Testing_equation_4
import Theorems.hex_07.hex_7b.Thm_MatrixSenseRank_Testing_fact_19
import Theorems.hex_10.hex_4e.Thm_MatrixSenseRank_Testing_fact_20

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat PowerSeries

namespace MatrixSenseRank.Testing.Dev.Cum

local notation "κ" => cumulantPolynomial

lemma recursion (a : ℕ → ℝ) (h0 : a 0 = 1) (n : ℕ) :
    a (n + 1) = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * κ a (i + 1) * a (n - i) := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, h0, cumulantPolynomial,
    Finset.sum_range (fun i => (n.choose i : ℝ) * κ a (i + 1) * a (n - i))]
  push_cast
  ring

/-! ### Laws -/

lemma rawMoment_eq (μ : Measure ℝ) (j : ℕ) : rawMoment μ j = ∫ x, x ^ j ∂μ := by
  simp [rawMoment, ProbabilityTheory.moment]

lemma rawMoment_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : rawMoment μ 0 = 1 := by
  simp [rawMoment_eq]

instance prob_sum (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (independentSum μ ν) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance prob_scaled (c : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (scaledLaw c μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

end MatrixSenseRank.Testing.Dev.Cum
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat

namespace MatrixSenseRank.Testing.Dev.Bounds

open MatrixSenseRank.Testing.Dev.Cum

local notation "κ" => cumulantPolynomial

lemma mom_le (a : ℕ → ℝ) (h0 : a 0 = 1) (N : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hk : ∀ j, 1 ≤ j → j ≤ N → |κ a j| ≤ ((j : ℝ) * β) ^ j) :
    ∀ n, n ≤ N → |a n| ≤ ((n : ℝ) ^ 2 * β) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro hmN
    cases m with
    | zero => simp [h0]
    | succ n =>
      rw [recursion a h0 n]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : ∀ j ∈ Finset.range (n + 1), |(n.choose j : ℝ) * κ a (j + 1) * a (n - j)|
          ≤ (((n : ℝ) + 1) * β ^ (n + 1)) *
            ((n.choose j : ℝ) * ((n : ℝ) + 1) ^ j * ((n : ℝ) * ((n : ℝ) + 1)) ^ (n - j)) := by
        intro j hj
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hA := ih (n - j) (by omega) (by omega)
        have hK := hk (j + 1) (by omega) (by omega)
        have h2 : (((j + 1 : ℕ) : ℝ) * β) ^ (j + 1)
            ≤ (((n : ℝ) + 1) * β) ^ (j + 1) := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hβ) _
          exact_mod_cast Nat.succ_le_succ hj'
        have h3 : (((n - j : ℕ) : ℝ) ^ 2 * β) ^ (n - j)
            ≤ ((n : ℝ) * ((n : ℝ) + 1) * β) ^ (n - j) := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hβ) _
          rw [sq]
          have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
          exact mul_le_mul this (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        calc (n.choose j : ℝ) * |κ a (j + 1)| * |a (n - j)|
            ≤ (n.choose j : ℝ) * (((n : ℝ) + 1) * β) ^ (j + 1)
                * ((n : ℝ) * ((n : ℝ) + 1) * β) ^ (n - j) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hK h2) (Nat.cast_nonneg _))
                (le_trans hA h3) (abs_nonneg _) (by positivity)
          _ = _ := by
              have : β ^ (n + 1) = β ^ (j + 1) * β ^ (n - j) := by
                rw [← pow_add]; congr 1; omega
              rw [this, mul_pow ((n : ℝ) * ((n : ℝ) + 1)), mul_pow ((n : ℝ) + 1) β,
                pow_succ ((n : ℝ) + 1) j]
              ring
      refine le_trans (Finset.sum_le_sum h1) ?_
      rw [← Finset.mul_sum]
      have h4 : ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((n : ℝ) + 1) ^ j * ((n : ℝ) * ((n : ℝ) + 1)) ^ (n - j)
          = (((n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) + 1)) ^ n := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4]
      have h5 : ((n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := by ring
      rw [h5]
      push_cast
      have h6 : (((n : ℝ) + 1) ^ 2 * β) ^ (n + 1)
          = (((n : ℝ) + 1) * β ^ (n + 1) * (((n : ℝ) + 1) ^ 2) ^ n) * ((n : ℝ) + 1) := by
        rw [mul_pow, pow_succ (((n : ℝ) + 1) ^ 2) n]
        ring
      rw [h6]
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))

end MatrixSenseRank.Testing.Dev.Bounds
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat Matrix InnerProductSpace

namespace MatrixSenseRank.Testing.Dev.Thm3

open MatrixSenseRank.Testing.Dev.Cum MatrixSenseRank.Testing.Dev.Bounds ProjLikeRetr.FixedRank

/-! ### The product normal law -/

instance pn_prob : IsProbabilityMeasure productNormal :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma pn_nbhd : MGFNeighborhood productNormal 1 :=
  ⟨one_pos, fun t ht => (fact_19.2.2 t ht).1⟩

lemma pn_finite (q : ℕ) : FiniteMoments productNormal q :=
  (fact_20.1 productNormal pn_prob 1 pn_nbhd).1 q

lemma pn_even (j : ℕ) (hj : 1 ≤ j) :
    cumulant productNormal (2 * j) = ((2 * j - 1).factorial : ℝ) :=
  fact_20.2.2.2.2.1 j hj

lemma pn_odd (j : ℕ) : cumulant productNormal (2 * j + 1) = 0 :=
  fact_20.2.2.2.2.2 j

lemma pn_m1 : rawMoment productNormal 1 = 0 := by
  have h := pn_odd 0
  unfold cumulant at h
  rw [mul_zero, zero_add, cumulantPolynomial, Fin.sum_univ_zero, sub_zero] at h
  exact h

lemma pn_m2 : rawMoment productNormal 2 = 1 := by
  have h := recursion (rawMoment productNormal) (rawMoment_zero _) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have h1 := pn_odd 0
  have h2 := pn_even 1 le_rfl
  unfold cumulant at h1 h2
  simp only [mul_zero, zero_add, mul_one, Nat.reduceAdd, Nat.reduceSub, Nat.factorial_one,
    Nat.cast_one] at h1 h2
  simp only [zero_add, Nat.reduceAdd, Nat.sub_zero, Nat.sub_self, h1, h2, mul_zero, zero_mul,
    rawMoment_zero, mul_one, Nat.choose_self, Nat.cast_one] at h
  exact h

lemma pn_floor (k : ℕ) : cumulantFloor productNormal k = 1 := by
  have h2 := pn_even 1 le_rfl
  simp only [mul_one, Nat.reduceSub, Nat.factorial_one, Nat.cast_one] at h2
  refine le_antisymm ?_ ?_
  · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (k + 1)))) ?_
    simp [h2]
  · refine Finset.le_inf' _ _ fun j _ => ?_
    rw [pn_even _ (by omega), Nat.abs_cast]
    exact_mod_cast Nat.factorial_pos _

lemma pn_moment (N : ℕ) : rawMoment productNormal N ≤ ((N : ℝ) ^ 2 * 1) ^ N := by
  refine le_trans (le_abs_self _) ?_
  refine mom_le (rawMoment productNormal) (rawMoment_zero _) N 1 zero_le_one
    (fun j hj _ => ?_) N le_rfl
  rw [mul_one]
  change |cumulant productNormal j| ≤ _
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · have e : j = 2 * m := by omega
    rw [e, pn_even m (by omega), Nat.abs_cast]
    exact_mod_cast le_trans (Nat.factorial_le_pow (2 * m - 1))
      (le_trans (Nat.pow_le_pow_left (by omega : 2 * m - 1 ≤ 2 * m) _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [hm, pn_odd, abs_zero]
    positivity

noncomputable def cc : ℝ := 8 ^ 16 * Real.exp 1 ^ 16

lemma pn_moment_poly (k : ℕ) (hk : 1 ≤ k) :
    rawMoment productNormal (4 * k + 4) ≤ Real.exp cc * (k ! : ℝ) ^ 17 := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans (pn_moment _) ?_
  have h1 : ((((4 * k + 4 : ℕ)) : ℝ) ^ 2 * 1) ^ (4 * k + 4) ≤ (8 * (k : ℝ)) ^ (16 * k) := by
    rw [mul_one, ← pow_mul]
    refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
      (pow_le_pow_right₀ (by linarith) (by omega))
    push_cast; linarith
  have h5 : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (k ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    rw [div_le_iff₀ (by positivity)] at h
    rwa [← Real.exp_nat_mul, mul_one]
  have h6 : cc ^ k ≤ Real.exp cc * (k ! : ℝ) := by
    have hc : 0 ≤ cc := by unfold cc; positivity
    have h := Real.pow_div_factorial_le_exp cc hc k
    rwa [div_le_iff₀ (by positivity)] at h
  refine le_trans h1 ?_
  calc (8 * (k : ℝ)) ^ (16 * k) = (8 ^ 16) ^ k * ((k : ℝ) ^ k) ^ 16 := by
        rw [mul_pow, pow_mul (8 : ℝ), ← pow_mul (k : ℝ), mul_comm k 16]
    _ ≤ (8 ^ 16) ^ k * (Real.exp 1 ^ k * (k ! : ℝ)) ^ 16 := by gcongr
    _ = cc ^ k * (k ! : ℝ) ^ 16 := by
        unfold cc
        rw [mul_pow (Real.exp 1 ^ k), mul_pow ((8 : ℝ) ^ 16), ← pow_mul (Real.exp 1),
          ← pow_mul (Real.exp 1), mul_comm k 16, mul_assoc]
    _ ≤ (Real.exp cc * (k ! : ℝ)) * (k ! : ℝ) ^ 16 := by gcongr
    _ = _ := by ring

/-! ### Gaussian characteristic functions -/

local notation "γ" => gaussianReal 0 1

lemma char_gauss (c : ℝ) :
    ∫ x, Complex.exp ((c : ℂ) * x * Complex.I) ∂γ = Complex.exp (-(c : ℂ) ^ 2 / 2) := by
  rw [← charFun_apply_real, charFun_gaussianReal]
  congr 1
  push_cast
  ring

lemma char_pi {m : ℕ} (c : Fin m → ℝ) :
    ∫ g, Complex.exp (((∑ i, c i * g i : ℝ) : ℂ) * Complex.I) ∂Measure.pi (fun _ : Fin m => γ)
      = Complex.exp (((-(∑ i, c i ^ 2) / 2 : ℝ)) : ℂ) := by
  have e : ∀ g : Fin m → ℝ, Complex.exp (((∑ i, c i * g i : ℝ) : ℂ) * Complex.I)
      = ∏ i, Complex.exp ((c i : ℂ) * (g i : ℂ) * Complex.I) := by
    intro g
    rw [← Complex.exp_sum]
    push_cast
    rw [Finset.sum_mul]
  simp only [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (f := fun (i : Fin m) (x : ℝ) => Complex.exp ((c i : ℂ) * (x : ℂ) * Complex.I))]
  simp only [char_gauss]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

lemma unit_int {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) :
    Integrable (fun a => Complex.exp ((f a : ℂ) * Complex.I)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun a => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

lemma char_pn (s : ℝ) :
    ∫ x, Complex.exp ((s : ℂ) * x * Complex.I) ∂productNormal
      = ∫ b, Complex.exp (((-(s ^ 2 * b ^ 2) / 2 : ℝ)) : ℂ) ∂γ := by
  unfold productNormal
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hint : Integrable (fun p : ℝ × ℝ => Complex.exp ((s : ℂ) * ((p.1 * p.2 : ℝ) : ℂ)
      * Complex.I)) (Measure.prod γ γ) := by
    have := unit_int (Measure.prod γ γ) (fun p => s * (p.1 * p.2)) (by fun_prop)
    simpa only [Complex.ofReal_mul] using this
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  have e : ∀ a : ℝ, Complex.exp ((s : ℂ) * ((a * b : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((s * b : ℝ) : ℂ) * (a : ℂ) * Complex.I) := by
    intro a; congr 1; push_cast; ring
  simp only [e]
  rw [char_gauss]
  congr 1
  push_cast; ring

/-- Rotation invariance of the standard Gaussian vector. -/
lemma rotate {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (ψ : (Fin m → ℝ) → ℂ) (hψ : Continuous ψ) :
    ∫ h, ψ (fun j => b.repr (WithLp.toLp 2 h) j) ∂Measure.pi (fun _ : Fin m => γ)
      = ∫ y, ψ y ∂Measure.pi (fun _ : Fin m => γ) := by
  have h1 : (Measure.pi (fun _ : Fin m => γ)).map (WithLp.toLp 2)
      = stdGaussian (EuclideanSpace ℝ (Fin m)) := map_pi_eq_stdGaussian
  have h2 : (stdGaussian (EuclideanSpace ℝ (Fin m))).map b.repr
      = stdGaussian (EuclideanSpace ℝ (Fin m)) := stdGaussian_map b.repr
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin m) => ψ (fun j => z j)) :=
    hψ.comp (PiLp.continuous_ofLp 2 _)
  have hm1 : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hm2 : Measurable b.repr := b.repr.continuous.measurable
  have e1 : ∫ h, ψ (fun j => b.repr (WithLp.toLp 2 h) j) ∂Measure.pi (fun _ : Fin m => γ)
      = ∫ z, ψ (fun j => b.repr z j) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    rw [← h1]
    exact (integral_map (f := fun z => ψ (fun j => b.repr z j)) hm1.aemeasurable
      (hc.comp b.repr.continuous).aestronglyMeasurable).symm
  have e2 : ∫ z, ψ (fun j => b.repr z j) ∂stdGaussian (EuclideanSpace ℝ (Fin m))
      = ∫ z, ψ (fun j => z j) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    conv_rhs => rw [← h2]
    rw [integral_map hm2.aemeasurable hc.aestronglyMeasurable]
  rw [e1, e2, ← h1, integral_map hm1.aemeasurable hc.aestronglyMeasurable]

/-- The law of `gᵀAh` is the law of `∑ σ_j x_j` with `x_j` i.i.d. product normal, as soon as
`|Ah|² = ∑ σ_j² (b_j · h)²` for an orthonormal basis `b`. -/
lemma law_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (σ : Fin m → ℝ)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (hq : ∀ h : Fin m → ℝ, ∑ i, (∑ j, A i j * h j) ^ 2
        = ∑ j, σ j ^ 2 * (b.repr (WithLp.toLp 2 h) j) ^ 2) :
    Measure.map (fun p : (Fin n → ℝ) × (Fin m → ℝ) => ∑ i, ∑ j, A i j * (p.1 i * p.2 j))
        ((Measure.pi (fun _ : Fin n => γ)).prod (Measure.pi (fun _ : Fin m => γ)))
      = Measure.map (fun x : Fin m → ℝ => ∑ j, σ j * x j)
        (Measure.pi (fun _ : Fin m => productNormal)) := by
  have hF : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
      ∑ i, ∑ j, A i j * (p.1 i * p.2 j)) := by fun_prop
  have hG : Measurable (fun x : Fin m → ℝ => ∑ j, σ j * x j) := by fun_prop
  have : IsProbabilityMeasure (Measure.map (fun x : Fin m → ℝ => ∑ j, σ j * x j)
      (Measure.pi (fun _ : Fin m => productNormal))) :=
    Measure.isProbabilityMeasure_map hG.aemeasurable
  have : IsProbabilityMeasure (Measure.map
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) => ∑ i, ∑ j, A i j * (p.1 i * p.2 j))
      ((Measure.pi (fun _ : Fin n => γ)).prod (Measure.pi (fun _ : Fin m => γ)))) :=
    Measure.isProbabilityMeasure_map hF.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_apply_real, integral_map hF.aemeasurable (by fun_prop),
    integral_map hG.aemeasurable (by fun_prop)]
  -- the right side factorises
  have hR : ∫ x, Complex.exp ((t : ℂ) * ((∑ j, σ j * x j : ℝ) : ℂ) * Complex.I)
        ∂Measure.pi (fun _ : Fin m => productNormal)
      = ∏ j, ∫ y, Complex.exp (((-((t * σ j) ^ 2 * y ^ 2) / 2 : ℝ)) : ℂ) ∂γ := by
    have e : ∀ x : Fin m → ℝ, Complex.exp ((t : ℂ) * ((∑ j, σ j * x j : ℝ) : ℂ) * Complex.I)
        = ∏ j, Complex.exp (((t * σ j : ℝ) : ℂ) * (x j : ℂ) * Complex.I) := by
      intro x
      rw [← Complex.exp_sum]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
    simp only [e]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (f := fun (j : Fin m) (x : ℝ) => Complex.exp (((t * σ j : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
    exact Finset.prod_congr rfl fun j _ => char_pn _
  have hint : Integrable (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
      Complex.exp ((t : ℂ) * ((∑ i, ∑ j, A i j * (p.1 i * p.2 j) : ℝ) : ℂ) * Complex.I))
      ((Measure.pi (fun _ : Fin n => γ)).prod (Measure.pi (fun _ : Fin m => γ))) := by
    have := unit_int ((Measure.pi (fun _ : Fin n => γ)).prod (Measure.pi (fun _ : Fin m => γ)))
      (fun p => t * ∑ i, ∑ j, A i j * (p.1 i * p.2 j)) (by fun_prop)
    simpa only [Complex.ofReal_mul] using this
  set ψ : (Fin m → ℝ) → ℂ := fun y =>
    ∏ j, Complex.exp (((-((t * σ j) ^ 2 * y j ^ 2) / 2 : ℝ)) : ℂ) with hψ
  have hL : ∀ h : Fin m → ℝ,
      ∫ g, Complex.exp ((t : ℂ) * ((∑ i, ∑ j, A i j * (g i * h j) : ℝ) : ℂ) * Complex.I)
        ∂Measure.pi (fun _ : Fin n => γ)
      = ψ (fun j => b.repr (WithLp.toLp 2 h) j) := by
    intro h
    have e : ∀ g : Fin n → ℝ,
        Complex.exp ((t : ℂ) * ((∑ i, ∑ j, A i j * (g i * h j) : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((∑ i, (t * ∑ j, A i j * h j) * g i : ℝ) : ℂ) * Complex.I) := by
      intro g
      rw [← Complex.ofReal_mul]
      congr 3
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [char_pi, hψ]
    simp only
    rw [← Complex.exp_sum, ← Complex.ofReal_sum]
    congr 2
    have h1 : ∑ i, (t * ∑ j, A i j * h j) ^ 2
        = ∑ j, (t * σ j) ^ 2 * (b.repr (WithLp.toLp 2 h) j) ^ 2 := by
      simp only [mul_pow]
      rw [← Finset.mul_sum, hq h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, ← Finset.sum_neg_distrib, Finset.sum_div]
  rw [hR, integral_prod_symm _ hint]
  simp only [hL]
  rw [rotate b ψ (by rw [hψ]; fun_prop), hψ]
  exact integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (f := fun (j : Fin m) (y : ℝ) => Complex.exp (((-((t * σ j) ^ 2 * y ^ 2) / 2 : ℝ)) : ℂ))

/-! ### Singular values -/

/-- Weights in `[0,1]` summing to at most `k` cannot beat the `k` largest values. -/
lemma top_k {m : ℕ} (k : ℕ) (hk : k < m ∨ k = m) (lam c : Fin m → ℝ) (hmono : Antitone lam)
    (hlam : ∀ i, 0 ≤ lam i) (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) (hc : ∑ i, c i ≤ k) :
    ∑ i, lam i * c i ≤ ∑ i, if i.val < k then lam i else 0 := by
  rcases hk with hk | hk
  swap
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [if_pos (hk ▸ i.isLt)]
    exact mul_le_of_le_one_right (hlam i) (h1 i)
  set t := lam ⟨k, hk⟩ with ht
  have key : ∀ i : Fin m, lam i * c i - (if i.val < k then lam i else 0)
      ≤ t * c i - (if i.val < k then t else 0) := by
    intro i
    by_cases hi : i.val < k
    · rw [if_pos hi, if_pos hi]
      have : t ≤ lam i := hmono (show i ≤ ⟨k, hk⟩ from le_of_lt hi)
      nlinarith [h1 i]
    · rw [if_neg hi, if_neg hi]
      have : lam i ≤ t := hmono (show ⟨k, hk⟩ ≤ i from le_of_not_gt hi)
      nlinarith [h0 i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hcount : (∑ i : Fin m, if i.val < k then t else 0) = t * k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
      rw [Fin.card_filter_val_lt]; omega
    rw [this, mul_comm]
  rw [hcount] at hsum
  have : t * ∑ i, c i ≤ t * k := mul_le_mul_of_nonneg_left hc (hlam _)
  linarith

/-- The vector of singular values of a unit matrix, with the properties the test needs. -/
lemma spectral {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (hA : frobenius A = 1) :
    ∃ (σ : Fin m → ℝ) (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))),
      (∀ h : Fin m → ℝ, ∑ i, (∑ j, A i j * h j) ^ 2
        = ∑ j, σ j ^ 2 * (b.repr (WithLp.toLp 2 h) j) ^ 2) ∧
      ∑ j, σ j ^ 2 = 1 ∧
      (Finset.univ.filter (fun j => σ j ≠ 0)).card ≤ A.rank ∧
      ∀ k, k ≤ min n m → ∀ U : Finset (Fin m), U.card ≤ k →
        singularTail k A ≤ ∑ j ∈ Finset.univ \ U, σ j ^ 2 := by
  classical
  set T := Matrix.toEuclideanLin A with hT
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hsymm := T.isSymmetric_adjoint_comp_self
  set lam : Fin m → ℝ := hsymm.eigenvalues hfr with hlam
  set v := hsymm.eigenvectorBasis hfr with hv
  have hmono : Antitone lam := hsymm.eigenvalues_antitone hfr
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => T.isPositive_adjoint_comp_self.nonneg_eigenvalues hfr i
  set σ : Fin m → ℝ := fun j => Real.sqrt (lam j) with hσ
  have hσ2 : ∀ j, σ j ^ 2 = lam j := fun j => Real.sq_sqrt (hlam0 j)
  have hTT : ∀ a c : Fin m, ⟪T (v a), T (v c)⟫_ℝ = if a = c then lam c else 0 := by
    intro a c
    have h1 : ⟪T (v a), T (v c)⟫_ℝ = ⟪v a, (LinearMap.adjoint T ∘ₗ T) (v c)⟫_ℝ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rw [h1, hv, hsymm.apply_eigenvectorBasis, inner_smul_right,
      orthonormal_iff_ite.mp (hsymm.eigenvectorBasis hfr).orthonormal a c]
    split_ifs <;> simp [hlam]
  have happ : ∀ (x : EuclideanSpace ℝ (Fin m)) (i : Fin n), (T x) i = ∑ j, A i j * x j := by
    intro x i
    rw [hT, Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct]
  have hsqn : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 = ∑ i, x i ^ 2 :=
    fun x => EuclideanSpace.real_norm_sq_eq x
  have hquad : ∀ x : EuclideanSpace ℝ (Fin m), ‖T x‖ ^ 2 = ∑ j, lam j * (v.repr x j) ^ 2 := by
    intro x
    have hx : T x = ∑ j, v.repr x j • T (v j) := by
      conv_lhs => rw [← v.sum_repr x]
      rw [map_sum]
      simp only [map_smul]
    rw [← real_inner_self_eq_norm_sq, hx, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, hTT, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hq : ∀ h : Fin m → ℝ, ∑ i, (∑ j, A i j * h j) ^ 2
      = ∑ j, σ j ^ 2 * (v.repr (WithLp.toLp 2 h) j) ^ 2 := by
    intro h
    simp only [hσ2]
    rw [← hquad, hsqn]
    exact Finset.sum_congr rfl fun i _ => by rw [happ]
  have hsumlam : ∑ j, lam j = 1 := by
    have hfrob : ∑ i, ∑ j, A i j ^ 2 = 1 := Real.sqrt_eq_one.mp hA
    have h1 : ∀ j, lam j = ∑ i, (T (v j)) i ^ 2 := by
      intro j
      rw [← hsqn, ← real_inner_self_eq_norm_sq, hTT, if_pos rfl]
    simp only [h1]
    rw [Finset.sum_comm, ← hfrob]
    refine Finset.sum_congr rfl fun i _ => ?_
    set r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j => A i j) with hr
    have h2 : ∀ j, (T (v j)) i = ⟪v j, r⟫_ℝ := by
      intro j
      rw [happ, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun l _ => by simp [hr]
    simp only [h2]
    rw [v.sum_sq_inner_right r, EuclideanSpace.real_norm_sq_eq]
  have hsv : ∀ i (hi : i < m), (sv A (i+1)) ^ 2 = lam ⟨i, hi⟩ := by
    intro i hi
    unfold sv
    rw [Nat.add_sub_cancel]
    exact T.sq_singularValues_of_lt hfr hi
  have hsv0 : ∀ i, n ≤ i → sv A (i+1) = 0 := by
    intro i hi
    unfold sv
    rw [Nat.add_sub_cancel]
    refine T.singularValues_eq_zero_iff_le_finrank_range.mpr ?_
    exact le_trans (Submodule.finrank_le _) (le_trans (le_of_eq finrank_euclideanSpace_fin) hi)
  refine ⟨σ, v, hq, by simp only [hσ2]; exact hsumlam, ?_, ?_⟩
  · have hrank : Module.finrank ℝ (LinearMap.range T) = A.rank := by
      rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact (Matrix.rank_eq_finrank_range_toLin A (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis).symm
    set s := Finset.univ.filter (fun j => σ j ≠ 0) with hs
    set f : s → LinearMap.range T := fun j => ⟨T (v j.val), LinearMap.mem_range_self _ _⟩ with hf
    have hne : ∀ j : s, lam j.val ≠ 0 := by
      intro j h0
      have := (Finset.mem_filter.mp j.property).2
      exact this (by simp [hσ, h0])
    have hli : LinearIndependent ℝ (fun j : s => T (v j.val)) := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun j h0 => hne j ?_) ?_
      · have := hTT j.val j.val
        rw [h0, inner_zero_left, if_pos rfl] at this
        exact this.symm
      · intro a c hac
        change ⟪T (v a.val), T (v c.val)⟫_ℝ = 0
        rw [hTT, if_neg (fun h => hac (Subtype.ext h))]
    have hli' : LinearIndependent ℝ f :=
      LinearIndependent.of_comp (LinearMap.range T).subtype hli
    have := hli'.fintype_card_le_finrank
    rwa [Fintype.card_coe, hrank] at this
  · intro k hkn U hU
    have hkm : k ≤ m := le_trans hkn (min_le_right _ _)
    set s : ℝ := ∑ i : Fin m, if i.val < k then lam i else 0 with hs
    have htail : singularTail k A = 1 - s := by
      have h1 : singularTail k A
          = ∑ i ∈ Finset.range m, if k ≤ i then (sv A (i+1)) ^ 2 else 0 := by
        unfold singularTail
        refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun i hi hni => ?_
        have : n ≤ i := by
          simp only [Finset.mem_range] at hi hni
          omega
        rw [hsv0 i this]; simp
      rw [h1, Finset.sum_range, ← hsumlam, hs, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsv i.val i.isLt]
      by_cases h : i.val < k
      · rw [if_neg (not_le.mpr h), if_pos h, sub_self]
      · rw [if_pos (not_lt.mp h), if_neg h, sub_zero]
    have hU' : ∑ j ∈ U, lam j ≤ s := by
      have h := top_k k (lt_or_eq_of_le hkm) lam (fun j => if j ∈ U then 1 else 0) hmono hlam0
        (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num)
        (by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast hU)
      simp only [mul_ite, mul_one, mul_zero] at h
      rwa [Finset.sum_ite_mem, Finset.univ_inter] at h
    have hsplit := Finset.sum_sdiff (f := lam) (Finset.subset_univ U)
    simp only [hσ2]
    rw [htail]
    linarith

/-! ### The theorem -/

instance matrixLaw_prob {n m : ℕ} (η : Measure ℝ) [IsProbabilityMeasure η]
    (A : Matrix (Fin n) (Fin m) ℝ) : IsProbabilityMeasure (observationLaw η A) := by
  unfold observationLaw coordinateLaw
  refine Measure.isProbabilityMeasure_map (Continuous.measurable ?_).aemeasurable
  unfold matrixObservation measurement
  refine Continuous.prodMk (continuous_matrix fun i j => by fun_prop) (by fun_prop)

lemma matrix_acc {n m T : ℕ} (test : StatisticalTest ℝ T) (η : Measure ℝ)
    [IsProbabilityMeasure η] (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixAcceptance test η A
      = acceptance test (Measure.map Prod.snd (observationLaw η A)) := by
  have : IsMarkovKernel test.val := test.property
  have : IsProbabilityMeasure (Measure.map Prod.snd (observationLaw η A)) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hmp : MeasurePreserving
      (fun (s : Fin T → Matrix (Fin n) (Fin m) ℝ × ℝ) (i : Fin T) => (s i).2)
      (Measure.pi (fun _ : Fin T => observationLaw η A))
      (Measure.pi (fun _ : Fin T => Measure.map Prod.snd (observationLaw η A))) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_snd, rfl⟩
  have hm : Measurable (fun s : Fin T → ℝ => test.accept s) :=
    (Kernel.measurable_coe test.val (MeasurableSet.singleton true)).ennreal_toReal
  unfold matrixAcceptance acceptance
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

lemma snd_law {n m : ℕ} (η : Measure ℝ) [IsProbabilityMeasure η]
    (A : Matrix (Fin n) (Fin m) ℝ) (σ : Fin m → ℝ)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (hq : ∀ h : Fin m → ℝ, ∑ i, (∑ j, A i j * h j) ^ 2
        = ∑ j, σ j ^ 2 * (b.repr (WithLp.toLp 2 h) j) ^ 2) :
    Measure.map Prod.snd (observationLaw η A) = labelLaw productNormal η σ := by
  have hobs : Measurable (matrixObservation A) := by
    refine Continuous.measurable ?_
    unfold matrixObservation measurement
    exact Continuous.prodMk (continuous_matrix fun i j => by fun_prop) (by fun_prop)
  have hF : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
      ∑ i, ∑ j, A i j * (p.1 i * p.2 j)) := by fun_prop
  have hG : Measurable (fun x : Fin m → ℝ => ∑ j, σ j * x j) := by fun_prop
  have hadd : Measurable (fun q : ℝ × ℝ => q.1 + q.2) := by fun_prop
  have h1 : Measure.map Prod.snd (observationLaw η A)
      = Measure.map (fun q : ℝ × ℝ => q.1 + q.2)
        ((Measure.map (fun p : (Fin n → ℝ) × (Fin m → ℝ) => ∑ i, ∑ j, A i j * (p.1 i * p.2 j))
          ((coordinateLaw (gaussianReal 0 1) n).prod
            (coordinateLaw (gaussianReal 0 1) m))).prod η) := by
    unfold observationLaw coordinateLaw
    conv_rhs => arg 2; arg 2; rw [← Measure.map_id (μ := η)]
    rw [Measure.map_prod_map _ _ hF measurable_id, Measure.map_map measurable_snd hobs,
      Measure.map_map hadd (hF.prodMap measurable_id)]
    rfl
  have h2 : labelLaw productNormal η σ
      = Measure.map (fun q : ℝ × ℝ => q.1 + q.2)
        ((Measure.map (fun x : Fin m → ℝ => ∑ j, σ j * x j)
          (coordinateLaw productNormal m)).prod η) := by
    unfold labelLaw coordinateLaw
    conv_rhs => arg 2; arg 2; rw [← Measure.map_id (μ := η)]
    rw [Measure.map_prod_map _ _ hG measurable_id,
      Measure.map_map hadd (hG.prodMap measurable_id)]
    rfl
  rw [h1, h2]
  unfold coordinateLaw
  rw [law_eq A σ b hq]

lemma main :
    ∃ a : ℝ, 0 < a ∧ ∃ d : ℕ, 1 ≤ d ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ (ε : ℝ), 0 < ε →
      ∀ (η : Measure ℝ), IsProbabilityMeasure η → FiniteMoments η (4 * k + 4) →
      ∃ (T : ℕ) (test : StatisticalTest ℝ T),
        T ≤ polynomialBound a d [(k.factorial : ℝ), rawMoment η (4 * k + 4),
          (1 / ε) ^ k] ∧
        SparsityGuarantee test productNormal η k (ε / 2) 1 ∧
        ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ), frobenius A = 1 →
          (A.rank ≤ k → (9 : ℝ) / 10 ≤ matrixAcceptance test η A) ∧
          (ε ≤ rankDistance k A → matrixAcceptance test η A ≤ (1 : ℝ) / 10) := by
  obtain ⟨a, ha, d, hd, h14⟩ := theorem_14
  set K : ℝ := 4 + Real.exp cc + Real.exp 2 with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨a * K ^ d, mul_pos ha (pow_pos hK0 _), 17 * d, by omega, ?_⟩
  intro k hk ε hε η _ hη
  obtain ⟨T, test, hT, hsg⟩ := h14 k productNormal η pn_prob inferInstance (pn_finite _) hη
    pn_m1 pn_m2 (by rw [pn_floor]; exact one_pos) 1 (ε / 2) le_rfl (half_pos hε)
  refine ⟨T, test, ?_, hsg, ?_⟩
  · refine le_trans hT ?_
    unfold polynomialBound
    refine Nat.ceil_mono ?_
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ d) ha.le
    all_goals simp only [List.sum_cons, List.sum_nil, pn_floor, inv_one, add_zero]
    all_goals
      have heven : Even (4 * k + 4) := ⟨2 * k + 2, by omega⟩
      have hmη : 0 ≤ rawMoment η (4 * k + 4) := by
        rw [rawMoment_eq]; exact integral_nonneg fun x => heven.pow_nonneg x
      have hmD : 0 ≤ rawMoment productNormal (4 * k + 4) := by
        rw [rawMoment_eq]; exact integral_nonneg fun x => heven.pow_nonneg x
      have hf : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    · positivity
    · obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + ((k ! : ℝ) + (rawMoment η (4 * k + 4) + (1 / ε) ^ k)) :=
        ⟨_, rfl⟩
      rw [← hS]
      have he0 : 0 ≤ (1 / ε) ^ k := by positivity
      have hS1 : 1 ≤ S := by rw [hS]; linarith
      have hS17 : S ≤ S ^ 17 := le_self_pow₀ hS1 (by omega)
      have hfS : (k ! : ℝ) ≤ S := by rw [hS]; linarith
      have h1 : rawMoment productNormal (4 * k + 4) ≤ Real.exp cc * S ^ 17 :=
        le_trans (pn_moment_poly k hk)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfS _) (by positivity))
      have h2 : (1 / (ε / 2)) ^ k ≤ Real.exp 2 * S ^ 17 := by
        have e : (1 / (ε / 2)) ^ k = 2 ^ k * (1 / ε) ^ k := by
          rw [← mul_pow]; congr 1; field_simp
        have h2k : (2 : ℝ) ^ k ≤ Real.exp 2 * (k ! : ℝ) := by
          have h := Real.pow_div_factorial_le_exp (2 : ℝ) (by norm_num) k
          rwa [div_le_iff₀ (by positivity)] at h
        have heS : (1 / ε) ^ k ≤ S := by rw [hS]; linarith
        rw [e]
        calc (2 : ℝ) ^ k * (1 / ε) ^ k ≤ (Real.exp 2 * S) * S :=
              mul_le_mul (le_trans h2k (mul_le_mul_of_nonneg_left hfS (by positivity))) heS he0
                (by positivity)
          _ = Real.exp 2 * S ^ 2 := by ring
          _ ≤ Real.exp 2 * S ^ 17 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
      have hsum : (k ! : ℝ) + rawMoment η (4 * k + 4) ≤ S := by rw [hS]; linarith
      have e : K * S ^ 17 = 4 * S ^ 17 + Real.exp cc * S ^ 17 + Real.exp 2 * S ^ 17 := by
        rw [hK]; ring
      rw [e]
      linarith
  · intro n m A hA
    obtain ⟨σ, b, hq, hσ1, hrank, htail⟩ := spectral A hA
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h
      · subst h0; simp at hσ1
      · exact h
    have hnorm : vectorNorm σ = 1 := by
      unfold vectorNorm; rw [hσ1, Real.sqrt_one]
    have h := hsg m σ hm (by rw [hnorm]; norm_num) (by rw [hnorm])
    rw [matrix_acc, snd_law η A σ b hq]
    refine ⟨fun hr => h.1 (le_trans hrank hr), fun hfar => h.2 ?_⟩
    have hkn : k ≤ min n m := by
      by_contra hc
      have hrk : A.rank ≤ k := by
        have h1 := A.rank_le_height
        have h2 := A.rank_le_width
        omega
      have hmem : A ∈ unitRankSet n m k := ⟨hrk, hA⟩
      have : rankDistance k A ≤ 0 := by
        refine csInf_le ⟨0, ?_⟩ ⟨A, hmem, ?_⟩
        · rintro _ ⟨B, _, rfl⟩
          exact Real.sqrt_nonneg _
        · simp [frobenius]
      linarith
    have heq := (equation_4 n m k hk hkn A hA).2.2
    have hsq : ε ^ 2 ≤ rankDistance k A ^ 2 := pow_le_pow_left₀ hε.le hfar 2
    refine le_csInf ?_ ?_
    · exact ⟨_, 0, by simp [IsSparse], rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [hnorm, div_one]
      set U := Finset.univ.filter (fun i => u i ≠ 0) with hU
      have h1 := htail k hkn U hu
      have h2 : ∑ j ∈ Finset.univ \ U, σ j ^ 2 ≤ ∑ j, (σ - u) j ^ 2 := by
        have e : ∑ j ∈ Finset.univ \ U, σ j ^ 2 = ∑ j ∈ Finset.univ \ U, (σ - u) j ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have : u j = 0 := by
            simpa [hU] using (Finset.mem_sdiff.mp hj).2
          simp [this]
        rw [e]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
          fun _ _ _ => sq_nonneg _
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith

end MatrixSenseRank.Testing.Dev.Thm3

namespace MatrixSenseRank.Testing

theorem chk_theorem_3 :
    ∃ a : ℝ, 0 < a ∧ ∃ d : ℕ, 1 ≤ d ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ (ε : ℝ), 0 < ε →
      ∀ (η : Measure ℝ), IsProbabilityMeasure η → FiniteMoments η (4 * k + 4) →
      ∃ (T : ℕ) (test : StatisticalTest ℝ T),
        T ≤ polynomialBound a d [(k.factorial : ℝ), rawMoment η (4 * k + 4),
          (1 / ε) ^ k] ∧
        SparsityGuarantee test productNormal η k (ε / 2) 1 ∧
        ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ), frobenius A = 1 →
          (A.rank ≤ k → (9 : ℝ) / 10 ≤ matrixAcceptance test η A) ∧
          (ε ≤ rankDistance k A → matrixAcceptance test η A ≤ (1 : ℝ) / 10) :=
  Dev.Thm3.main

end MatrixSenseRank.Testing

end

theorem solution : type_of% @MatrixSenseRank.Testing.chk_theorem_3 := @MatrixSenseRank.Testing.chk_theorem_3
