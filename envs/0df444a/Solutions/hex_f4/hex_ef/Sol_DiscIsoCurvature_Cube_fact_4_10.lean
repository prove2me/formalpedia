-- Prove2me | solution 1 for DiscIsoCurvature.Cube.fact_4_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:02:07.555551+00:00
-- url     : https://prove2.me/submissions/cf2d90b7-c3e1-4428-9c5c-2d988d667906

import Mathlib
import Definitions.hex_c8.hex_62.Def_DiscIsoCurvature_Cube_Basic
import Definitions.hex_aa.hex_87.Def_DiscIsoCurvature_Cube_Semigroup
import Definitions.hex_57.hex_e2.Def_DiscIsoCurvature_Cube_Curvature

section
namespace DiscIsoCurvature.Cube.Dev.Common

end DiscIsoCurvature.Cube.Dev.Common
end

section
namespace DiscIsoCurvature.Cube.Dev.Heat

open NormedSpace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pow_nonneg_entries (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) :
    ∀ i j, 0 ≤ (B ^ k) i j := by
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hB l j)

open scoped Matrix.Norms.Operator in
theorem exp_nonneg_entries (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ (exp B) i j := by
  intro i j
  rw [exp_eq_tsum ℝ]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) B
  show 0 ≤ (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • B ^ n)) i j
  have hs' : Summable (fun n : ℕ => (((n.factorial : ℝ)⁻¹ • B ^ n : Matrix ι ι ℝ) : ι → ι → ℝ)) := hs
  have e1 := tsum_apply hs' (x := i)
  have e2 := tsum_apply (Pi.summable.1 hs' i) (x := j)
  have e3 : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • B ^ n : Matrix ι ι ℝ)) i j =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • B ^ n : Matrix ι ι ℝ) i j := by
    erw [e1]; erw [e2]
  rw [e3]
  refine tsum_nonneg fun k => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (pow_nonneg_entries B hB k i j)

open scoped Matrix.Norms.Operator in
theorem exp_nonneg_of_offdiag (A : Matrix ι ι ℝ) (h : ∀ i j, i ≠ j → 0 ≤ A i j) :
    ∀ i j, 0 ≤ (exp A) i j := by
  set c : ℝ := ∑ i, |A i i| with hc
  have hdiag : ∀ i, |A i i| ≤ c := fun i =>
    Finset.single_le_sum (f := fun i => |A i i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hB : ∀ i j, 0 ≤ (A + algebraMap ℝ (Matrix ι ι ℝ) c) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [hdiag i, neg_abs_le (A i i)]
    · simp only [Matrix.add_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, add_zero]
      exact h i j hij
  have hA : A = (A + algebraMap ℝ (Matrix ι ι ℝ) c) + algebraMap ℝ (Matrix ι ι ℝ) (-c) := by
    rw [add_assoc, ← map_add]; simp
  intro i j
  have hcomm : Commute (A + algebraMap ℝ (Matrix ι ι ℝ) c) (algebraMap ℝ (Matrix ι ι ℝ) (-c)) :=
    (Algebra.commutes _ _).symm
  rw [hA, Matrix.exp_add_of_commute _ _ hcomm]
  have he : exp (algebraMap ℝ (Matrix ι ι ℝ) (-c)) =
      algebraMap ℝ (Matrix ι ι ℝ) (Real.exp (-c)) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.algebraMap_exp_comm (-c)).symm
  rw [he]
  simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  have := exp_nonneg_entries _ hB i j
  simp only [Algebra.algebraMap_eq_smul_one] at this
  exact mul_nonneg (Real.exp_nonneg _) this

theorem pow_rowsum (A : Matrix ι ι ℝ) (h : ∀ i, ∑ j, A i j = 0) (k : ℕ) (i : ι) :
    ∑ j, (A ^ k) i j = if k = 0 then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ']
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih]
    simp [h]

open scoped Matrix.Norms.Operator in
theorem exp_rowsum (A : Matrix ι ι ℝ) (h : ∀ i, ∑ j, A i j = 0) (i : ι) :
    ∑ j, (exp A) i j = 1 := by
  rw [exp_eq_tsum ℝ]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  have hs' : Summable (fun n : ℕ => (((n.factorial : ℝ)⁻¹ • A ^ n : Matrix ι ι ℝ) : ι → ι → ℝ)) := hs
  have hj : ∀ j, HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • A ^ n : Matrix ι ι ℝ) i j)
      ((∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • A ^ n : Matrix ι ι ℝ)) i j) := by
    intro j
    have e1 := tsum_apply hs' (x := i)
    have e2 := tsum_apply (Pi.summable.1 hs' i) (x := j)
    have e3 : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • A ^ n : Matrix ι ι ℝ)) i j =
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • A ^ n : Matrix ι ι ℝ) i j := by
      erw [e1]; erw [e2]
    rw [e3]
    exact ((Pi.summable.1 (Pi.summable.1 hs' i) j)).hasSum
  have H := hasSum_sum (s := Finset.univ) (fun j _ => hj j)
  have H2 : HasSum (fun n : ℕ => ∑ j, ((n.factorial : ℝ)⁻¹ • A ^ n : Matrix ι ι ℝ) i j) 1 := by
    have : (fun n : ℕ => ∑ j, ((n.factorial : ℝ)⁻¹ • A ^ n : Matrix ι ι ℝ) i j) =
        fun n : ℕ => if n = 0 then (1 : ℝ) else 0 := by
      funext n
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, pow_rowsum A h]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn]
    rw [this]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  exact H.unique H2

end DiscIsoCurvature.Cube.Dev.Heat
end

section
namespace DiscIsoCurvature.Cube.Dev.Markov

theorem generator_rowsum {n : ℕ} (q : Fin n → BoolCube n → ℝ) (x : BoolCube n) :
    ∑ y, generator q x y = 0 := by
  unfold generator
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

theorem generator_offdiag {n : ℕ} (q : Fin n → BoolCube n → ℝ) (hq : IsPositive q)
    (x y : BoolCube n) (h : x ≠ y) : 0 ≤ generator q x y := by
  unfold generator
  refine Finset.sum_nonneg fun i _ => ?_
  have : ¬ (y = x) := fun e => h e.symm
  simp only [this, if_false, sub_zero]
  exact mul_nonneg (hq i x).le (by split_ifs <;> norm_num)

theorem heat_nonneg {n : ℕ} (q : Fin n → BoolCube n → ℝ) (hq : IsPositive q) (t : ℝ) (ht : 0 ≤ t)
    (x y : BoolCube n) : 0 ≤ heat q t x y := by
  unfold heat
  refine Heat.exp_nonneg_of_offdiag _ (fun i j hij => ?_) x y
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg ht (generator_offdiag q hq i j hij)

theorem heat_rowsum {n : ℕ} (q : Fin n → BoolCube n → ℝ) (t : ℝ) (x : BoolCube n) :
    ∑ y, heat q t x y = 1 := by
  unfold heat
  refine Heat.exp_rowsum _ (fun i => ?_) x
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, generator_rowsum, mul_zero]

theorem semigroup_zero {n : ℕ} (q : Fin n → BoolCube n → ℝ) (f : BoolCube n → ℝ) :
    semigroup q 0 f = f := by
  unfold semigroup heat
  simp

theorem semigroup_apply {n : ℕ} (q : Fin n → BoolCube n → ℝ) (t : ℝ) (f : BoolCube n → ℝ)
    (x : BoolCube n) : semigroup q t f x = ∑ y, heat q t x y * f y := by
  unfold semigroup Matrix.mulVec
  rfl

/-- Minkowski for a probability weight. -/
theorem minkowski {ι Y : Type*} [Fintype ι] [Fintype Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    (a : ι → Y → ℝ) :
    Real.sqrt (∑ i, (∑ y, p y * a i y) ^ 2) ≤
      ∑ y, p y * Real.sqrt (∑ i, a i y ^ 2) := by
  set S : ι → ℝ := fun i => ∑ y, p y * a i y with hS
  set N := Real.sqrt (∑ i, S i ^ 2) with hN
  set K := ∑ y, p y * Real.sqrt (∑ i, a i y ^ 2) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (Real.sqrt_nonneg _)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hNsq : N ^ 2 = ∑ i, S i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h1 : ∑ i, S i ^ 2 = ∑ y, p y * ∑ i, S i * a i y := by
    calc ∑ i, S i ^ 2 = ∑ i, S i * ∑ y, p y * a i y := by simp [sq, hS]
      _ = ∑ i, ∑ y, p y * (S i * a i y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ y, ∑ i, p y * (S i * a i y) := Finset.sum_comm
      _ = ∑ y, p y * ∑ i, S i * a i y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
  have h2 : ∀ y, ∑ i, S i * a i y ≤ N * Real.sqrt (∑ i, a i y ^ 2) := fun y =>
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 : N ^ 2 ≤ N * K := by
    rw [hNsq, h1, hK, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    calc p y * ∑ i, S i * a i y ≤ p y * (N * Real.sqrt (∑ i, a i y ^ 2)) :=
          mul_le_mul_of_nonneg_left (h2 y) (hp y)
      _ = N * (p y * Real.sqrt (∑ i, a i y ^ 2)) := by ring
  rcases hN0.eq_or_lt with h | h
  · rw [← h]; exact hK0
  · nlinarith

/-- Jensen for a probability weight. -/
theorem jensen {Y : Type*} [Fintype Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (s : Y → ℝ) : (∑ y, p y * s y) ^ 2 ≤ ∑ y, p y * s y ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => Real.sqrt (p y))
    (fun y => Real.sqrt (p y) * s y)
  have e1 : ∀ y, Real.sqrt (p y) * (Real.sqrt (p y) * s y) = p y * s y := fun y => by
    rw [← mul_assoc, Real.mul_self_sqrt (hp y)]
  have e2 : ∀ y, Real.sqrt (p y) ^ 2 = p y := fun y => Real.sq_sqrt (hp y)
  have e3 : ∀ y, (Real.sqrt (p y) * s y) ^ 2 = p y * s y ^ 2 := fun y => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3, h1, one_mul] at this
  exact this

end DiscIsoCurvature.Cube.Dev.Markov
end

section
namespace DiscIsoCurvature.Cube.Dev.F410
open Markov

theorem gamma_eq_sq {n : ℕ} (w q : Fin n → BoolCube n → ℝ) (hq : IsPositive q) (hw : IsPositive w)
    (g : BoolCube n → ℝ) (x : BoolCube n) :
    gamma w q g g x = ∑ i, (delta w q i g x) ^ 2 := by
  unfold gamma gammaI delta
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : 0 ≤ 1 / 2 * w i x * q i x := by
    have := hq i x; have := hw i x; positivity
  rw [mul_pow, Real.sq_sqrt h]; ring

theorem gamma_nonneg {n : ℕ} (w q : Fin n → BoolCube n → ℝ) (hq : IsPositive q)
    (hw : IsPositive w) (g : BoolCube n → ℝ) (x : BoolCube n) : 0 ≤ gamma w q g g x := by
  rw [gamma_eq_sq w q hq hw]; exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem l2_absDelta {n : ℕ} (w q : Fin n → BoolCube n → ℝ) (hq : IsPositive q)
    (hw : IsPositive w) (g : BoolCube n → ℝ) (x : BoolCube n) :
    l2norm (fun i => absDelta w q i g x) = Real.sqrt (gamma w q g g x) := by
  unfold l2norm
  rw [gamma_eq_sq w q hq hw]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold absDelta; rw [sq_abs]

theorem semiExt_zero {n : ℕ} (μ : BoolCube n → ℝ) (q : Fin n → BoolCube n → ℝ)
    (h : BoolCube n → ℝ) : semigroupExt μ q 0 h = h := by
  unfold semigroupExt
  rw [dif_neg WithTop.zero_ne_top]
  simp [semigroup_zero]

theorem semiExt_coe {n : ℕ} (μ : BoolCube n → ℝ) (q : Fin n → BoolCube n → ℝ) (t : NNReal)
    (h : BoolCube n → ℝ) : semigroupExt μ q (t : WithTop NNReal) h = semigroup q (t : ℝ) h := by
  unfold semigroupExt
  rw [dif_neg WithTop.coe_ne_top]
  have : (WithTop.untop (t : WithTop NNReal) WithTop.coe_ne_top) = t := by
    rw [← WithTop.coe_eq_coe]; exact WithTop.coe_untop _ _
  rw [this]

end DiscIsoCurvature.Cube.Dev.F410

namespace DiscIsoCurvature.Cube
open Dev.Markov Dev.F410

theorem chk_fact_4_10 {n : ℕ} (μ : BoolCube n → ℝ) (q w : Fin n → BoolCube n → ℝ)
    (hμ : IsDist μ) (hq : IsPositive q) (hrev : IsReversible μ q) (hw : IsPositive w) (ρ : ℝ)
    (h0 : CSGEAt μ q w ρ 0) :
    WGE q w ρ ∧ SGE q w ρ := by
  have hSGE : SGE q w ρ := by
    intro f t ht x
    lift t to NNReal using ht with tt
    have h := h0 f tt x
    rw [zero_add] at h
    simp only [semiExt_zero, semiExt_coe] at h
    rw [← l2_absDelta w q hq hw (semigroup q (tt : ℝ) f) x]
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hm := minkowski (fun y => heat q (tt : ℝ) x y) (heat_nonneg q hq (tt : ℝ) tt.2 x)
      (fun i y => absDelta w q i f y)
    simp only [semigroup_apply]
    have e : ∀ y, l2norm (fun i => absDelta w q i f y) = Real.sqrt (gamma w q f f y) :=
      fun y => l2_absDelta w q hq hw f y
    unfold l2norm at e
    simp only [e] at hm
    unfold l2norm
    simp only [semigroup_apply]
    exact hm
  refine ⟨?_, hSGE⟩
  intro f t ht x
  have h1 := hSGE f t ht x
  have hG := gamma_nonneg w q hq hw (semigroup q t f) x
  have hJ := jensen (fun y => heat q t x y) (heat_nonneg q hq t ht x) (heat_rowsum q t x)
    (fun y => Real.sqrt (gamma w q f f y))
  simp only [semigroup_apply] at h1 ⊢
  have hs : ∀ y, Real.sqrt (gamma w q f f y) ^ 2 = gamma w q f f y := fun y =>
    Real.sq_sqrt (gamma_nonneg w q hq hw f y)
  simp only [hs] at hJ
  calc gamma w q (semigroup q t f) (semigroup q t f) x
      = Real.sqrt (gamma w q (semigroup q t f) (semigroup q t f) x) ^ 2 := (Real.sq_sqrt hG).symm
    _ ≤ (Real.exp (-ρ * t) * ∑ y, heat q t x y * Real.sqrt (gamma w q f f y)) ^ 2 := by
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = Real.exp (-2 * ρ * t) * (∑ y, heat q t x y * Real.sqrt (gamma w q f f y)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ (Real.exp_nonneg _)

end DiscIsoCurvature.Cube
end

theorem solution : type_of% @DiscIsoCurvature.Cube.chk_fact_4_10 := @DiscIsoCurvature.Cube.chk_fact_4_10
