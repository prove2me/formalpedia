-- Prove2me | solution 1 for CEPolytopeHard.eq_9_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:42:52.060609+00:00
-- url     : https://prove2.me/submissions/d7f252df-1852-4bd3-97b0-1810e5dfc33d

import Mathlib
import Definitions.hex_23.hex_28.Def_CEPolytopeHard_nnorm
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_53.hex_50.Def_CEPolytopeHard_geo
import Definitions.hex_99.hex_30.Def_CEPolytopeHard_condVar
import Definitions.hex_1c.hex_c4.Def_CEPolytopeHard_hEnt
import Theorems.hex_85.hex_22.Thm_CEPolytopeHard_Red_geo_basic
set_option autoImplicit false
namespace CEPolytopeHard.FB
open CEPolytopeHard
section norms
variable {ι : Type} [Fintype ι]
lemma nnorm_sq (v : ι → ℝ) : nnorm v ^ 2 = (1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2 := by
  unfold nnorm
  rw [Real.sq_sqrt]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => sq_nonneg _)
lemma nnorm_nonneg' (v : ι → ℝ) : 0 ≤ nnorm v := Real.sqrt_nonneg _
lemma ndot_le (u v : ι → ℝ) :
    (1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c ≤ nnorm u * nnorm v := by
  have hD : (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h2 : ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c) ^ 2 ≤
      ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c ^ 2) * ((1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2) := by
    have : ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c) ^ 2 =
        (1 / (Fintype.card ι : ℝ)) ^ 2 * (∑ c, u c * v c) ^ 2 := by ring
    rw [this]
    have h3 : ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c ^ 2) * ((1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2)
        = (1 / (Fintype.card ι : ℝ)) ^ 2 * ((∑ c, u c ^ 2) * ∑ c, v c ^ 2) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  calc (1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c
      ≤ |(1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c| := le_abs_self _
    _ ≤ Real.sqrt (((1 / (Fintype.card ι : ℝ)) * ∑ c, u c ^ 2) *
          ((1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2)) := Real.abs_le_sqrt h2
    _ = nnorm u * nnorm v := by
      unfold nnorm
      rw [Real.sqrt_mul (mul_nonneg hD (Finset.sum_nonneg fun c _ => sq_nonneg _))]
lemma nnorm_add_le (u v : ι → ℝ) : nnorm (u + v) ≤ nnorm u + nnorm v := by
  have h1 : nnorm (u + v) ^ 2 ≤ (nnorm u + nnorm v) ^ 2 := by
    rw [nnorm_sq]
    have e : (1 / (Fintype.card ι : ℝ)) * ∑ c, (u + v) c ^ 2 =
        (1 / (Fintype.card ι : ℝ)) * ∑ c, u c ^ 2 + 2 * ((1 / (Fintype.card ι : ℝ)) * ∑ c, u c * v c)
          + (1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2 := by
      simp only [Pi.add_apply]
      rw [mul_comm 2, mul_assoc, ← mul_add, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e, ← nnorm_sq, ← nnorm_sq]
    nlinarith [ndot_le u v]
  exact abs_le_of_sq_le_sq' h1 (add_nonneg (nnorm_nonneg' u) (nnorm_nonneg' v)) |>.2
lemma nnorm_smul (a : ℝ) (v : ι → ℝ) : nnorm (a • v) = |a| * nnorm v := by
  unfold nnorm
  have : (1 / (Fintype.card ι : ℝ)) * ∑ c, (a • v) c ^ 2 =
      a ^ 2 * ((1 / (Fintype.card ι : ℝ)) * ∑ c, v c ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
lemma nnorm_neg (v : ι → ℝ) : nnorm (-v) = nnorm v := by
  have := nnorm_smul (-1) v
  simpa using this
lemma nnorm_sub_le (u v : ι → ℝ) : nnorm (u - v) ≤ nnorm u + nnorm v := by
  have := nnorm_add_le u (-v)
  rwa [← sub_eq_add_neg, nnorm_neg] at this
lemma nnorm_sub_comm (u v : ι → ℝ) : nnorm (u - v) = nnorm (v - u) := by
  rw [← neg_sub, nnorm_neg]
lemma nnorm_zero' : nnorm (0 : ι → ℝ) = 0 := by
  simp [nnorm]
lemma nnorm_sum_le {κ : Type} (s : Finset κ) (g : κ → ι → ℝ) :
    nnorm (∑ j ∈ s, g j) ≤ ∑ j ∈ s, nnorm (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nnorm_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nnorm_add_le _ _).trans (by linarith)
lemma nnorm_wsum_le {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (g : κ → ι → ℝ) :
    nnorm (∑ j, w j • g j) ≤ ∑ j, w j * nnorm (g j) := by
  refine (nnorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [nnorm_smul, abs_of_nonneg (hw j)]
lemma nnorm_le_one {v : ι → ℝ} (hv : ∀ c, |v c| ≤ 1) : nnorm v ≤ 1 := by
  unfold nnorm
  rw [Real.sqrt_le_one]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · have hD : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h
    rw [div_mul_eq_mul_div, one_mul, div_le_one hD]
    calc ∑ c, v c ^ 2 ≤ ∑ _c : ι, (1 : ℝ) := Finset.sum_le_sum fun c _ => by
            have := hv c
            nlinarith [abs_nonneg (v c), sq_abs (v c)]
      _ = Fintype.card ι := by simp
lemma nnorm_le_one_of_Icc {u v : ι → ℝ} (hu : u ∈ Set.Icc (0 : ι → ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ι → ℝ) 1) : nnorm (u - v) ≤ 1 := by
  apply nnorm_le_one
  intro c
  have h1 := hu.1 c; have h2 := hu.2 c; have h3 := hv.1 c; have h4 := hv.2 c
  simp only [Pi.zero_apply, Pi.one_apply] at h1 h2 h3 h4
  rw [Pi.sub_apply, abs_le]; constructor <;> linarith
lemma nnorm_le_one_of_Icc' {v : ι → ℝ} (hv : v ∈ Set.Icc (0 : ι → ℝ) 1) : nnorm v ≤ 1 := by
  have := nnorm_le_one_of_Icc hv (show (0 : ι → ℝ) ∈ Set.Icc (0 : ι → ℝ) 1 from
    ⟨le_refl _, zero_le_one⟩)
  simpa using this
lemma wvar {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∑ j, w j = 1) (y : κ → ℝ) (c : ℝ) :
    ∑ j, w j * (y j - c) ^ 2 =
      ∑ j, w j * (y j - ∑ a, w a * y a) ^ 2 + (∑ a, w a * y a - c) ^ 2 := by
  set m := ∑ a, w a * y a with hm
  have h1 : ∑ j, w j * (y j - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, ← hm, sub_self]
  have e : ∀ j, w j * (y j - c) ^ 2 =
      w j * (y j - m) ^ 2 + 2 * (m - c) * (w j * (y j - m)) + (m - c) ^ 2 * w j := fun j => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hw]
  ring
lemma wvar_vec {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∑ j, w j = 1) (v : κ → ι → ℝ)
    (c : ι → ℝ) :
    ∑ j, w j * nnorm (v j - c) ^ 2 =
      ∑ j, w j * nnorm (v j - ∑ a, w a • v a) ^ 2 + nnorm (∑ a, w a • v a - c) ^ 2 := by
  simp only [nnorm_sq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have key : ∀ c', ∑ j, w j * (v j c' - c c') ^ 2 =
      ∑ j, w j * (v j c' - ∑ a, w a * v a c') ^ 2 + (∑ a, w a * v a c' - c c') ^ 2 :=
    fun c' => wvar w hw (fun j => v j c') (c c')
  have swap : ∀ F : κ → ι → ℝ, ∑ j, w j * ((1 / (Fintype.card ι : ℝ)) * ∑ c', F j c') =
      (1 / (Fintype.card ι : ℝ)) * ∑ c', ∑ j, w j * F j c' := by
    intro F
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  rw [swap, swap, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun c' _ => key c'
lemma mean_min {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∑ j, w j = 1) (v : κ → ι → ℝ)
    (c : ι → ℝ) :
    ∑ j, w j * nnorm (v j - ∑ a, w a • v a) ^ 2 ≤ ∑ j, w j * nnorm (v j - c) ^ 2 := by
  rw [wvar_vec w hw v c]
  exact le_add_of_nonneg_right (sq_nonneg _)
lemma wjensen {κ : Type} [Fintype κ] (w : κ → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1)
    (a : κ → ℝ) : ∑ j, w j * a j ≤ Real.sqrt (∑ j, w j * a j ^ 2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun j => w j * a j) (f := w)
    (g := fun j => w j * a j ^ 2) Finset.univ (fun j _ => hw0 j)
    (fun j _ => mul_nonneg (hw0 j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  rw [hw, one_mul] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)
lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
end norms
lemma stat_swap {k : ℕ} (μ : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (hW : ∀ j, ∑ i, μ i * W i j = μ j) (F : Fin k → ℝ) :
    ∑ i, μ i * ∑ j, W i j * F j = ∑ j, μ j * F j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hW j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
end CEPolytopeHard.FB
namespace CEPolytopeHard.FB
open CEPolytopeHard
lemma geo_entry {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (i a : Fin k) :
    (1 - t) * ∑ j, geo P t i j * P j a = geo P t i a - t * (if i = a then 1 else 0) := by
  obtain ⟨-, h, -⟩ := Red.geo_basic P hP t ht0 ht1
  have := congrFun (congrFun h i) a
  rw [Matrix.mul_apply] at this
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  rw [Finset.mul_sum]
  have e : ∑ j, geo P t i j * ((1 - t) * P j a) = ∑ j, (1 - t) * (geo P t i j * P j a) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e] at this
  have e2 : (t * if i = a then (1:ℝ) else 0) = if i = a then t else 0 := by split_ifs <;> simp
  rw [e2]
  linarith
lemma geo_rowsum {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (i : Fin k) : ∑ j, geo P t i j = 1 :=
  (Red.geo_basic P hP t ht0 ht1).2.2.2.2.1.2 i
lemma geo_nonneg {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (i j : Fin k) : 0 ≤ geo P t i j :=
  (Red.geo_basic P hP t ht0 ht1).2.2.2.2.1.1 i j
lemma geo_stat {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (j : Fin k) :
    ∑ i, μ i * geo P t i j = μ j :=
  ((Red.geo_basic P hP t ht0 ht1).2.2.2.2.2.1 μ hμ).2.2 j
lemma resolvent_real {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (y : Fin k → ℝ) (i : Fin k) :
    ∑ j, geo P s i j * (y j - ∑ a, P j a * y a) =
      s / (1 - s) * (y i - ∑ j, geo P s i j * y j) := by
  have hS : (1 - s) * ∑ j, geo P s i j * ∑ a, P j a * y a = ∑ a, geo P s i a * y a - s * y i := by
    have : ∑ j, geo P s i j * ∑ a, P j a * y a = ∑ a, (∑ j, geo P s i j * P j a) * y a := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, Finset.mul_sum]
    have e : ∀ a, (1 - s) * ((∑ j, geo P s i j * P j a) * y a) =
        geo P s i a * y a - s * (if i = a then y a else 0) := fun a => by
      rw [← mul_assoc, geo_entry P hP s hs0 hs1.le i a]
      split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  have h1s : (1 - s) ≠ 0 := by linarith
  simp only [mul_sub, Finset.sum_sub_distrib]
  field_simp
  linear_combination (-1 : ℝ) * hS
lemma resolvent_vec {k : ℕ} {ι : Type} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (y : Fin k → ι → ℝ) (i : Fin k) :
    ∑ j, geo P s i j • (y j - ∑ a, P j a • y a) =
      (s / (1 - s)) • (y i - ∑ j, geo P s i j • y j) := by
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact resolvent_real P hP s hs0 hs1 (fun j => y j c) i
lemma xbar_mem {k : ℕ} {ι : Type} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (x : Fin k → ι → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ι → ℝ) 1)
    (i : Fin k) : xbar P x s i ∈ Set.Icc (0 : ι → ℝ) 1 := by
  constructor
  · intro c
    simp only [xbar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (geo_nonneg P hP s hs0 hs1 i j) ((hx j).1 c)
  · intro c
    simp only [xbar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    calc ∑ j, geo P s i j * x j c ≤ ∑ j, geo P s i j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((hx j).2 c)
            (geo_nonneg P hP s hs0 hs1 i j)
      _ = 1 := by simp only [mul_one]; exact geo_rowsum P hP s hs0 hs1 i
lemma geo_one_xbar {k : ℕ} {ι : Type} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P)
    (x : Fin k → ι → ℝ) (i : Fin k) : xbar P x 1 i = x i := by
  have h1 := (Red.geo_basic P hP 1 one_pos le_rfl).2.2.2.2.2.2
  simp only [xbar, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
end CEPolytopeHard.FB
namespace CEPolytopeHard.FB
open CEPolytopeHard
lemma eq9_pt {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (x : Fin k → ι → ℝ) (f : (ι → ℝ) → ι → ℝ) (α : ℝ) (hα0 : 0 < α)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (i : Fin k) :
    nnorm (x i - xbar P x s i) ≤
      (1 - s) / s * ∑ j, geo P s i j * ∑ a, P j a *
        (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) := by
  have h1 : ∀ j, (∑ a, P j a • (α • (f (x a) - x a)) +
      (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) = x j - ∑ a, P j a • x a := by
    intro j
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  have key : x i - xbar P x s i = ((1 - s) / s) • ∑ j, geo P s i j •
      (∑ a, P j a • (α • (f (x a) - x a)) + (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) := by
    simp only [h1]
    rw [resolvent_vec P hP s hs0 hs1 x i, smul_smul]
    have : (1 - s) / s * (s / (1 - s)) = 1 := by
      have : (1 - s) ≠ 0 := by linarith
      field_simp
    rw [this, one_smul]
    rfl
  have hc : 0 ≤ (1 - s) / s := div_nonneg (by linarith) hs0.le
  rw [key, nnorm_smul, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (nnorm_wsum_le _ (geo_nonneg P hP s hs0 hs1.le i) _).trans
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (geo_nonneg P hP s hs0 hs1.le i j))
  calc nnorm (∑ a, P j a • (α • (f (x a) - x a)) +
        (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))))
      ≤ nnorm (∑ a, P j a • (α • (f (x a) - x a))) +
        nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) := nnorm_add_le _ _
    _ ≤ ∑ a, P j a * nnorm (α • (f (x a) - x a)) +
        nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) :=
          add_le_add_left (nnorm_wsum_le _ (hP.1 j) _) _
    _ = _ := by
      simp only [nnorm_smul, abs_of_pos hα0, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hP.2 j, one_mul]
theorem eq9 {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (x : Fin k → ι → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ι → ℝ) 1) (f : (ι → ℝ) → ι → ℝ)
    (hf : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, f y ∈ Set.Icc (0 : ι → ℝ) 1) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (η : ℝ)
    (hη : ∑ j, μ j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) ≤ η) :
    (∀ s : ℝ, 0 < s → s < 1 →
      ∑ i, μ i * nnorm (x i - xbar P x s i) ≤
        (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ∧
      (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
        (α + η) / s) ∧
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      ∑ i, μ i * nnorm (x i - xbar P x s i) ≤ (α + η) / s ∧
      condVar P μ x s ≤ ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 ∧
      ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 =
        2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c ∧
      2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c =
        2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c ∧
      2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c ≤
        2 * ∑ i, μ i * nnorm (x i - xbar P x s i) ∧
      condVar P μ x s ≤ 2 * (α + η) / s) := by
  have hη0 : 0 ≤ η := le_trans (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hμ.1 j) (nnorm_nonneg' _)) hη
  have part1 : ∀ s : ℝ, 0 < s → s < 1 →
      ∑ i, μ i * nnorm (x i - xbar P x s i) ≤
        (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ∧
      (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
        (α + η) / s := by
    intro s hs0 hs1
    constructor
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (eq9_pt P hP x f α hα0 s hs0 hs1 i) (hμ.1 i)
    · rw [stat_swap μ (geo P s) (geo_stat P hP s hs0 hs1.le μ hμ)]
      have hZ : ∀ j, ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
          α + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) := by
        intro j
        calc _ ≤ ∑ a, P j a * (α + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by
                have := nnorm_le_one_of_Icc (hf (x a) (hx a)) (hx a)
                nlinarith) (hP.1 j a)
          _ = _ := by rw [← Finset.sum_mul, hP.2 j, one_mul]
      have hsum : ∑ j, μ j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
          α + η := by
        calc _ ≤ ∑ j, μ j * (α + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hZ j) (hμ.1 j)
          _ = α * ∑ j, μ j + ∑ j, μ j * nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c))) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ ≤ α + η := by rw [hμ.2.1, mul_one]; linarith
      calc (1 - s) / s * _ ≤ (1 - s) / s * (α + η) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg (by linarith) hs0.le)
        _ ≤ (α + η) / s := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs0]
            nlinarith
  refine ⟨part1, ?_⟩
  intro s hs0 hs1
  set D : ℝ := (Fintype.card ι : ℝ) with hD
  have hrow := geo_rowsum P hP s hs0 hs1
  have hstat := geo_stat P hP s hs0 hs1 μ hμ
  have c1 : ∑ i, μ i * nnorm (x i - xbar P x s i) ≤ (α + η) / s := by
    rcases hs1.lt_or_eq with h | h
    · exact (part1 s hs0 h).1.trans (part1 s hs0 h).2
    · subst h
      simp only [geo_one_xbar P hP x, sub_self, nnorm_zero', mul_zero, Finset.sum_const_zero]
      positivity
  have c2 : condVar P μ x s ≤ ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mean_min (fun j => geo P s i j) (hrow i) x (x i)) (hμ.1 i)
  have c3 : ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 =
      2 / D * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c := by
    set Sq : Fin k → ℝ := fun j => ∑ c, x j c ^ 2 with hSq
    have hpt : ∀ i j, nnorm (x j - x i) ^ 2 =
        2 / D * ∑ c, (x i c - x j c) * x i c + (1 / D) * (Sq j - Sq i) := by
      intro i j
      rw [nnorm_sq, hSq]
      show (1 / D) * ∑ c, (x j - x i) c ^ 2 = _
      simp only [Pi.sub_apply]
      rw [show 2 / D = 1 / D * 2 by ring, mul_assoc, ← mul_add]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hB : ∀ i, ∑ j, geo P s i j * ((1 / D) * (Sq j - Sq i)) =
        (1 / D) * ∑ j, geo P s i j * Sq j - (1 / D) * Sq i := by
      intro i
      have e : ∀ j, geo P s i j * ((1 / D) * (Sq j - Sq i)) =
          (1 / D) * (geo P s i j * Sq j) - ((1 / D) * Sq i) * geo P s i j := fun j => by ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, mul_one]
    have hBsum : ∑ i, μ i * ∑ j, geo P s i j * ((1 / D) * (Sq j - Sq i)) = 0 := by
      simp only [hB]
      have e : ∀ i, μ i * ((1 / D) * ∑ j, geo P s i j * Sq j - (1 / D) * Sq i) =
          (1 / D) * (μ i * ∑ j, geo P s i j * Sq j) - (1 / D) * (μ i * Sq i) := fun i => by ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [stat_swap μ (geo P s) hstat Sq]
      ring
    calc ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2
        = ∑ i, μ i * ∑ j, geo P s i j * (2 / D * ∑ c, (x i c - x j c) * x i c) +
          ∑ i, μ i * ∑ j, geo P s i j * ((1 / D) * (Sq j - Sq i)) := by
          simp only [hpt, mul_add, Finset.sum_add_distrib]
      _ = 2 / D * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c := by
          rw [hBsum, add_zero]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun c _ => by ring
  have c4 : 2 / D * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c =
      2 / D * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c := by
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hxb : ∀ c, xbar P x s i c = ∑ j, geo P s i j * x j c := fun c => by
      simp [xbar, Finset.sum_apply]
    simp only [hxb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : ∀ j, geo P s i j * ((x i c - x j c) * x i c) =
        (x i c * x i c) * geo P s i j - x i c * (geo P s i j * x j c) := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i]
    ring
  have c5 : 2 / D * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c ≤
      2 * ∑ i, μ i * nnorm (x i - xbar P x s i) := by
    have e : 2 / D * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c =
        2 * ∑ i, μ i * ((1 / D) * ∑ c, (x i - xbar P x s i) c * x i c) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 i)
    calc _ ≤ nnorm (x i - xbar P x s i) * nnorm (x i) := ndot_le _ _
      _ ≤ nnorm (x i - xbar P x s i) * 1 :=
          mul_le_mul_of_nonneg_left (nnorm_le_one_of_Icc' (hx i)) (nnorm_nonneg' _)
      _ = _ := mul_one _
  refine ⟨c1, c2, c3, c4, c5, ?_⟩
  calc condVar P μ x s ≤ _ := c2
    _ = _ := c3
    _ = _ := c4
    _ ≤ _ := c5
    _ ≤ 2 * ((α + η) / s) := by linarith
    _ = 2 * (α + η) / s := by ring
end CEPolytopeHard.FB
open CEPolytopeHard
theorem solution {k : ℕ} {ι : Type} [Fintype ι] (P : Matrix (Fin k) (Fin k) ℝ)
    (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ) (x : Fin k → ι → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ι → ℝ) 1) (f : (ι → ℝ) → ι → ℝ)
    (hf : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, f y ∈ Set.Icc (0 : ι → ℝ) 1) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (η : ℝ)
    (hη : ∑ j, μ j * nnorm (x j - ∑ a, P j a • (x a + α • (f (x a) - x a))) ≤ η) :
    (∀ s : ℝ, 0 < s → s < 1 →
      ∑ i, μ i * nnorm (x i - xbar P x s i) ≤
        (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ∧
      (1 - s) / s * ∑ i, μ i * ∑ j, geo P s i j * ∑ a, P j a *
          (α * nnorm (f (x a) - x a) + nnorm (x j - ∑ c, P j c • (x c + α • (f (x c) - x c)))) ≤
        (α + η) / s) ∧
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      ∑ i, μ i * nnorm (x i - xbar P x s i) ≤ (α + η) / s ∧
      condVar P μ x s ≤ ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 ∧
      ∑ i, μ i * ∑ j, geo P s i j * nnorm (x j - x i) ^ 2 =
        2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c ∧
      2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ j, geo P s i j * ∑ c, (x i c - x j c) * x i c =
        2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c ∧
      2 / (Fintype.card ι : ℝ) * ∑ i, μ i * ∑ c, (x i c - xbar P x s i c) * x i c ≤
        2 * ∑ i, μ i * nnorm (x i - xbar P x s i) ∧
      condVar P μ x s ≤ 2 * (α + η) / s) :=
  CEPolytopeHard.FB.eq9 P hP μ hμ x hx f hf α hα0 hα1 η hη
