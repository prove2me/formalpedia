-- Prove2me | solution 1 for PauliPureTomo.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T01:27:35.751626+00:00
-- url     : https://prove2.me/submissions/d7c24dce-cdb3-4d2b-9893-041fa36c4786

import Mathlib
import Definitions.hex_44.hex_3b.Def_PauliPureTomo_rademacherSuccess
open PauliPureTomo
set_option autoImplicit false
noncomputable section
namespace RadTail

theorem weight_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (b : Bool) :
    0 ≤ radWeight x b := by
  rcases hx with ⟨hx₀, hx₁⟩
  cases b <;> norm_num [radWeight, sgn] <;> linarith

theorem prod_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {m : ℕ} (y : Fin m → Bool) :
    0 ≤ ∏ a, radWeight x (y a) :=
  Finset.prod_nonneg fun _ _ => weight_nonneg hx _

theorem weight_sum (x : ℝ) : ∑ b, radWeight x b = 1 := by
  norm_num [Fintype.sum_bool, radWeight, sgn]
  ring

theorem total (x : ℝ) (m : ℕ) :
    (∑ y : Fin m → Bool, ∏ a, radWeight x (y a)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool) (fun _ b => radWeight x b)]
  simp only [weight_sum, Finset.prod_const_one]

theorem inter {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (P Q : (ℕ → Bool) → Prop) :
    radProb x m P + radProb x m Q - 1 ≤ radProb x m (fun y => P y ∧ Q y) := by
  classical
  unfold radProb
  rw [sub_le_iff_le_add]
  conv_rhs => rhs; rw [← total x m]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hp := prod_nonneg hx y
  by_cases hP : P (extendStream y) <;> by_cases hQ : Q (extendStream y) <;>
    simp [hP, hQ, hp]

private theorem exp_one {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : |t| ≤ 1 / 2) :
    (∑ b, radWeight x b * Real.exp (t * (sgn b - x))) ≤ Real.exp (t ^ 2) := by
  have h : ∀ b, |t * (sgn b - x)| ≤ 1 := by
    intro b
    have hb : |sgn b - x| ≤ 2 := by
      rcases hx with ⟨hx₀, hx₁⟩
      cases b <;> norm_num [sgn, abs_le] <;> constructor <;> linarith
    rw [abs_mul]
    exact (mul_le_mul ht hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  calc
    _ ≤ ∑ b, radWeight x b * (1 + t * (sgn b - x) + (t * (sgn b - x)) ^ 2) := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hx b)
      linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h b))).2]
    _ = 1 + t ^ 2 - (t * x) ^ 2 := by
      norm_num [Fintype.sum_bool, radWeight, sgn]
      ring
    _ ≤ _ := by linarith only [sq_nonneg (t * x), Real.add_one_le_exp (t ^ 2)]

private theorem exp_set {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : |t| ≤ 1 / 2)
    {m : ℕ} (s : Finset (Fin m)) :
    (∑ y : Fin m → Bool, (∏ a, radWeight x (y a)) *
      Real.exp (t * ∑ a ∈ s, (sgn (y a) - x))) ≤ Real.exp ((s.card : ℝ) * t ^ 2) := by
  let f (a : Fin m) (b : Bool) := radWeight x b *
    (if a ∈ s then Real.exp (t * (sgn b - x)) else 1)
  calc
    _ = ∑ y : Fin m → Bool, ∏ a, f a (y a) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [f]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.mul_sum, Real.exp_sum]
    _ = ∏ a, ∑ b, f a b := (Fintype.prod_sum (κ := fun _ : Fin m => Bool) f).symm
    _ = ∏ a ∈ s, ∑ b, f a b := by
      refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      simp only [f, if_neg ha, mul_one, weight_sum]
    _ ≤ ∏ _a ∈ s, Real.exp (t ^ 2) := by
      refine Finset.prod_le_prod (fun a _ => Finset.sum_nonneg fun b _ => ?_) ?_
      · unfold f
        exact mul_nonneg (weight_nonneg hx _) (by split <;> positivity)
      · intro a ha
        simpa only [f, if_pos ha] using exp_one hx ht
    _ = _ := by rw [Finset.prod_const, Real.exp_nat_mul]

private theorem exp_block {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : |t| ≤ 1 / 2)
    {m start n : ℕ} (hfit : start + n ≤ m) (hn : 0 < n) :
    (∑ y : Fin m → Bool, (∏ a, radWeight x (y a)) *
      Real.exp (t * ((blockMean (extendStream y) start n - x) * n))) ≤
        Real.exp ((n : ℝ) * t ^ 2) := by
  let e : Fin n ↪ Fin m := {
    toFun := fun i => ⟨start + i.val, by omega⟩
    inj' := by
      intro i j hij
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij)) }
  let s := Finset.univ.map e
  have hc : s.card = n := by simp [s]
  have hs (y : Fin m → Bool) :
      (∑ a ∈ s, (sgn (y a) - x)) = (blockMean (extendStream y) start n - x) * n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul, sub_mul, blockMean,
      div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), mul_comm x]
    rw [← Fin.sum_univ_eq_sum_range (fun a => sgn (extendStream y (start + a))) n]
    unfold s
    rw [Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [extendStream, dif_pos (by omega : start + a.val < m)]
    rfl
  have h := exp_set hx ht s
  simp_rw [hs, hc] at h
  exact h

private theorem exp_cover {z t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hz : 2 * t < z) :
    1 ≤ Real.exp (-2 * n * t ^ 2) * Real.exp (t * (z * n)) := by
  rw [← Real.exp_add, Real.one_le_exp_iff]
  nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hz.le)) (Nat.cast_nonneg (α := ℝ) n)]

private theorem block_raw {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    {m start n : ℕ} (hfit : start + n ≤ m) (hn : 0 < n) :
    1 - 2 * Real.exp (-(n : ℝ) * t ^ 2) ≤
      radProb x m (fun y => |blockMean y start n - x| ≤ 2 * t) := by
  classical
  let w (y : Fin m → Bool) := ∏ a, radWeight x (y a)
  let Z (y : Fin m → Bool) := blockMean (extendStream y) start n - x
  let f (u : ℝ) (y : Fin m → Bool) := Real.exp (-2 * n * t ^ 2) *
    Real.exp (u * (Z y * n))
  have hf (u : ℝ) (hu : |u| = t) :
      (∑ y, w y * f u y) ≤ Real.exp (-(n : ℝ) * t ^ 2) := by
    have h := exp_block hx (hu.le.trans ht') hfit hn
    calc
      _ = Real.exp (-2 * n * t ^ 2) * ∑ y, w y * Real.exp (u * (Z y * n)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
      _ ≤ Real.exp (-2 * n * t ^ 2) * Real.exp ((n : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, ← sq_abs u, hu]
        congr 1
        ring
  rw [sub_le_iff_le_add, two_mul (Real.exp _), ← add_assoc]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (hf t (abs_of_nonneg ht)))
    (hf (-t) (by rw [abs_neg, abs_of_nonneg ht])))
  unfold radProb
  conv_lhs => rw [← total x m]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hp : 0 ≤ w y := prod_nonneg hx y
  change w y ≤ w y * (if |Z y| ≤ 2 * t then 1 else 0) + w y * f t y + w y * f (-t) y
  rw [← mul_add, ← mul_add]
  apply le_mul_of_one_le_right hp
  have hpos (u : ℝ) : 0 ≤ f u y := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  split
  · linarith only [hpos t, hpos (-t)]
  next hz =>
    rcases lt_abs.mp (lt_of_not_ge hz) with h | h
    · have h₁ : 1 ≤ f t y := exp_cover n ht h
      linarith only [h₁, hpos (-t)]
    · have h₂ : 1 ≤ f (-t) y := by
        unfold f
        simpa only [neg_mul, mul_neg] using exp_cover n ht h
      linarith only [h₂, hpos t]

theorem block (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m start j : ℕ)
    (hfit : start + 4 ^ j * baseN0 K α ≤ m) :
    1 - 2 * α ^ 4 ≤ radProb x m (fun y =>
      |blockMean y start (4 ^ j * baseN0 K α) - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j) := by
  let t := 0.025 * ((1 : ℝ) / 2) ^ j
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := by
    unfold t
    linarith only [pow_le_one₀ (n := j) (by norm_num : 0 ≤ (1 : ℝ) / 2) (by norm_num)]
  have hl : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα hα1)
  have hb : 0 < baseN0 K α := Nat.mul_pos (by omega) (Nat.ceil_pos.mpr hl)
  have hn : 0 < 4 ^ j * baseN0 K α := by positivity
  have he : 0.05 * ((1 : ℝ) / 2) ^ j = 2 * t := by unfold t; ring
  rw [he]
  refine le_trans ?_ (block_raw hx ht ht' hfit hn)
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) _
  have htj : (4 : ℝ) ^ j * t ^ 2 = 0.025 ^ 2 := by
    unfold t
    rw [mul_pow, mul_left_comm, ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
    norm_num
  have hlb : 1000000 * Real.log (1 / α) ≤ (baseN0 K α : ℝ) := by
    unfold baseN0
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hK) (Nat.le_ceil _) hl.le (Nat.cast_nonneg _)
  have halpha : Real.log (1 / α) = -Real.log α := by rw [one_div, Real.log_inv]
  rw [← Real.exp_log (pow_pos hα 4), Real.exp_le_exp, Real.log_pow, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, neg_mul, mul_right_comm, htj]
  norm_num
  linarith only [hlb, hl, halpha]

end RadTail

namespace P19

lemma mono {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ)
    {P Q : (ℕ → Bool) → Prop} (h : ∀ y, P y → Q y) : radProb x m P ≤ radProb x m Q := by
  classical
  unfold radProb
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ?_
  · split_ifs with hP hQ hQ
    · exact le_rfl
    · exact (hQ (h _ hP)).elim
    · exact zero_le_one
    · exact le_rfl
  · exact RadTail.prod_nonneg hx y

-- At a positive selected level, the preceding test has failed.
lemma upper {x z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ)
    (hfail : 0 < j → |z| ≤ ((1 : ℝ) / 2) ^ (j - 1))
    (hgood : |z - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ (j - 1)) :
    |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ j := by
  cases j with
  | zero =>
      have hx' : |x| ≤ 1 := abs_le.mpr hx
      norm_num
      linarith
  | succ j =>
      specialize hfail (Nat.succ_pos j)
      simp only [Nat.add_sub_cancel] at hfail hgood
      rw [pow_succ]
      linarith [abs_sub_abs_le_abs_sub x z, abs_sub_comm x z,
        show 0 < ((1 : ℝ) / 2) ^ j by positivity]

end P19

namespace P21

lemma product_bound {x a b : ℝ} {j : ℕ} (hx : |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ j)
    (ha : |a - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hb : |b - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j) :
    a * b ≤ 16 / 4 ^ j := by
  have bound (z : ℝ) (hz : |z - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j) :
      |z| ≤ 4 * ((1 : ℝ) / 2) ^ j := by
    linarith only [hx, hz, abs_sub_abs_le_abs_sub z x,
      show 0 < ((1 : ℝ) / 2) ^ j by positivity]
  calc
    _ ≤ |a * b| := le_abs_self _
    _ = |a| * |b| := abs_mul _ _
    _ ≤ (4 * ((1 : ℝ) / 2) ^ j) * (4 * ((1 : ℝ) / 2) ^ j) :=
      mul_le_mul (bound _ ha) (bound _ hb) (abs_nonneg _) (by positivity)
    _ = 16 * (((1 : ℝ) / 2) * (1 / 2)) ^ j := by rw [mul_pow]; ring
    _ = _ := by
      rw [show ((1 : ℝ) / 2) * (1 / 2) = 1 / 4 by norm_num, div_pow, one_pow]
      ring

-- If levelCheck is nonzero, the preceding test and the two mean estimates
-- force the product below its truncation threshold.
lemma agreement {K j : ℕ} {α x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (y : ℕ → Bool)
    (ha : |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hb : |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hp : |blockMean y (mLevel K α j / 2) (4 ^ (j - 1) * baseN0 K α) - x| ≤
      0.05 * ((1 : ℝ) / 2) ^ (j - 1)) :
    uStat K α j y * levelCheck K α j y = uTilde K α j y * levelCheck K α j y := by
  by_cases h : levelCheck K α j y = 0
  · simp [h]
  have hx' : |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ j := by
    unfold levelCheck at h
    split at h
    next i hf =>
      have hi : i = j := by
        by_contra hne
        simp [hne] at h
      subst i
      simp only [List.find?_range_eq_some, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt] at hf
      exact P19.upper hx j (fun hj => hf.2.2 (j - 1) (by omega)) hp
    next => exact (h rfl).elim
  unfold uTilde
  rw [min_eq_left (show uStat K α j y ≤ 16 / 4 ^ j from product_bound hx' ha hb)]

end P21

private lemma clip_prob (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 - 6 * α ^ 4 ≤ radProb x (mLevel K α j) (fun y =>
      uStat K α j y * levelCheck K α j y = uTilde K α j y * levelCheck K α j y) := by
  let m := mLevel K α j
  have hm : m = 4 ^ j * baseN0 K α * 4 := by unfold m mLevel; ring
  have hq : m / 4 = 4 ^ j * baseN0 K α := by rw [hm, Nat.mul_div_cancel _ (by decide)]
  let A := fun y => |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j
  let B := fun y => |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j
  let P := fun y => |blockMean y (m / 2) (4 ^ (j - 1) * baseN0 K α) - x| ≤
    0.05 * ((1 : ℝ) / 2) ^ (j - 1)
  have hA : 1 - 2 * α ^ 4 ≤ radProb x m A := by
    unfold A mu1
    rw [show mLevel K α j / 4 = 4 ^ j * baseN0 K α from hq]
    exact RadTail.block K hK α ha ha' x hx m 0 j (by omega)
  have hB : 1 - 2 * α ^ 4 ≤ radProb x m B := by
    unfold B mu2
    rw [show mLevel K α j / 4 = 4 ^ j * baseN0 K α from hq]
    exact RadTail.block K hK α ha ha' x hx m (4 ^ j * baseN0 K α) j (by omega)
  have hP : 1 - 2 * α ^ 4 ≤ radProb x m P := by
    apply RadTail.block K hK α ha ha' x hx m (m / 2) (j - 1)
    have hp : 4 ^ (j - 1) * baseN0 K α ≤ 4 ^ j * baseN0 K α :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hAB := RadTail.inter hx m A B
  have hABP := RadTail.inter hx m (fun y => A y ∧ B y) P
  refine le_trans ?_ (hABP.trans (P19.mono hx m ?_))
  · linarith only [hA, hB, hP, hAB]
  · exact fun y hy => P21.agreement hx y hy.1.1 hy.1.2 hy.2

namespace P22Proof

private abbrev SeqB := ℕ → Bool
private def dropB (m : ℕ) (y : SeqB) : SeqB := fun i => y (m + i)
private def localB (m : ℕ) (f : SeqB → ℝ) : Prop :=
  ∀ y z, (∀ i < m, y i = z i) → f y = f z

private lemma dropB_append {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool) :
    dropB m (extendStream (Fin.append a b)) = extendStream b := by
  funext i
  by_cases hi : i < n
  · simp only [dropB, extendStream, dif_pos (Nat.add_lt_add_left hi m), dif_pos hi]
    exact Fin.append_right a b ⟨i, hi⟩
  · simp [dropB, extendStream, hi]

private lemma rad_one (x : ℝ) (m : ℕ) : radExp x m (fun _ => 1) = 1 := by
  have hd : ∑ b : Bool, radWeight x b = 1 := by
    simp [radWeight, sgn]
    ring
  simp only [radExp, mul_one]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => radWeight x b)]
  simp only [hd, Finset.prod_const_one]

private lemma rad_split (x : ℝ) (m n : ℕ) (f g : SeqB → ℝ) (hf : localB m f) :
    radExp x (m+n) (fun y => f y * g (dropB m y)) = radExp x m f * radExp x n g := by
  unfold radExp
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Bool) m n), Fintype.sum_prod_type,
      Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have ha : f (extendStream (Fin.append a b)) = f (extendStream a) := by
    apply hf
    intro i hi
    simp only [extendStream, dif_pos (show i < m+n by omega), dif_pos hi]
    exact Fin.append_left a b ⟨i, hi⟩
  change (∏ i, radWeight x (Fin.append a b i)) *
    (f (extendStream (Fin.append a b)) * g (dropB m (extendStream (Fin.append a b)))) = _
  rw [ha, dropB_append, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

private lemma rad_prefix (x : ℝ) {m n : ℕ} (hmn : m ≤ n) (f : SeqB → ℝ) (hf : localB m f) :
    radExp x n f = radExp x m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simpa only [mul_one, rad_one] using rad_split x m k f (fun _ => 1) hf

private lemma rad_coord (x : ℝ) {m i : ℕ} (hi : i < m) :
    radExp x m (fun y => sgn (y i)) = x := by
  have h := rad_split x i 1 (fun _ => 1) (fun y => sgn (y 0)) (by intro _ _ _; rfl)
  simp only [dropB, add_zero, one_mul, rad_one] at h
  rw [rad_prefix x hi _ (by intro y z h; exact congrArg sgn (h i (by omega))), h]
  unfold radExp
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simp [extendStream, sgn, radWeight]
  ring

private lemma mean_local (n : ℕ) : localB n (fun y => blockMean y 0 n) := by
  intro y z hyz
  dsimp only [blockMean]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [zero_add, hyz i (Finset.mem_range.mp hi)]

private lemma mean_exp (x : ℝ) {n : ℕ} (hn : 0 < n) :
    radExp x n (fun y => blockMean y 0 n) = x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [radExp, blockMean, zero_add, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : (∑ i ∈ Finset.range n, radExp x n (fun y => sgn (y i))) = ∑ _i ∈ Finset.range n, x :=
    Finset.sum_congr rfl fun _ hi => rad_coord x (Finset.mem_range.mp hi)
  unfold radExp at h
  rw [h]
  simp [hn']

private def testB (K : ℕ) (α : ℝ) (y : SeqB) (b : ℕ) : Bool :=
  decide (((1 : ℝ) / 2) ^ b < |blockMean y 0 (4 ^ b * baseN0 K α)|)

private def tagB (K : ℕ) (α : ℝ) (j : ℕ) (y : SeqB) : ℝ :=
  if (List.range (j+1)).find? (testB K α y) = some j then 1 else 0

private lemma tag_local (K : ℕ) (α : ℝ) (j : ℕ) :
    localB (4 ^ j * baseN0 K α) (tagB K α j) := by
  intro y z hyz
  have h : (List.range (j+1)).find? (testB K α y) =
      (List.range (j+1)).find? (testB K α z) := by
    apply List.find?_congr
    intro b hb
    have hle : 4 ^ b * baseN0 K α ≤ 4 ^ j * baseN0 K α :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ
        (List.mem_range.mp hb)))
    have he : blockMean y 0 (4 ^ b * baseN0 K α) = blockMean z 0 (4 ^ b * baseN0 K α) :=
      mean_local _ y z (fun i hi => hyz i (hi.trans_le hle))
    unfold testB
    rw [he]
  unfold tagB
  rw [h]

private lemma find_prefix (p : ℕ → Bool) {j k : ℕ} (hjk : j ≤ k) :
    ((List.range (k+1)).find? p = some j) ↔ ((List.range (j+1)).find? p = some j) := by
  have h : k+1 = j+1+(k-j) := by omega
  rw [h, List.range_add, List.find?_append]
  cases (List.range (j+1)).find? p with
  | some a => rfl
  | none =>
    change ((List.map (fun n => j + 1 + n) (List.range (k-j))).find? p = some j) ↔ _
    constructor
    · intro hf
      obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      omega
    · simp

private lemma tag_prob (K : ℕ) (α x : ℝ) (j : ℕ) (hj : j ≤ levelsJ α) :
    radExp x (4 ^ j * baseN0 K α) (tagB K α j) = levelProbAt K α x j := by
  have hle : 4 ^ j * baseN0 K α ≤ levelLen K α :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
  rw [← rad_prefix x hle _ (tag_local K α j)]
  unfold radExp levelProbAt radProb
  apply Finset.sum_congr rfl
  intro y _
  have hiff : levelOf K α (extendStream y) = j ↔
      (List.range (j+1)).find? (testB K α (extendStream y)) = some j := by
    rw [← find_prefix _ hj]
    change (match (List.range (levelsJ α + 1)).find? (testB K α (extendStream y)) with
      | some b => b
      | none => levelsJ α + 1) = j ↔ _
    cases (List.range (levelsJ α + 1)).find? (testB K α (extendStream y)) with
    | some a => simp
    | none => simp; omega
  simp only [tagB, hiff]

private lemma mean_drop (y : SeqB) (s n : ℕ) :
    blockMean (dropB s y) 0 n = blockMean y s n := by
  simp only [blockMean, dropB, zero_add]

private lemma check_tag (K : ℕ) (α : ℝ) (j : ℕ) (y : SeqB) :
    levelCheck K α j y = tagB K α j (dropB (mLevel K α j / 2) y) := by
  unfold levelCheck tagB testB
  simp only [mean_drop]
  cases (List.range (j+1)).find? (fun b => decide (((1 : ℝ) / 2) ^ b <
    |blockMean y (mLevel K α j / 2) (4 ^ b * baseN0 K α)|)) <;> simp

private lemma unclipped_exp (K : ℕ) (α x : ℝ) (j : ℕ) (hj : j ≤ levelsJ α)
    (hbase : 0 < baseN0 K α) :
    radExp x (mLevel K α j) (fun y => uStat K α j y * levelCheck K α j y) =
      x ^ 2 * levelProbAt K α x j := by
  let n := 4 ^ j * baseN0 K α
  have hn : 0 < n := by unfold n; positivity
  have hM : mLevel K α j = 4 * n := by unfold mLevel n; ring
  have hQ : mLevel K α j / 4 = n := by omega
  have hH : mLevel K α j / 2 = n + n := by omega
  calc
    _ = radExp x (n + (n + (n + n))) (fun y => blockMean y 0 n *
        (blockMean (dropB n y) 0 n * tagB K α j (dropB n (dropB n y)))) := by
      rw [show mLevel K α j = n + (n + (n+n)) by omega]
      congr 1
      funext y
      have h : dropB n (dropB n y) = dropB (n+n) y := by
        funext i
        simp [dropB, add_assoc]
      rw [h, mean_drop, check_tag, hH]
      unfold uStat mu1 mu2
      rw [hQ, mul_assoc]
    _ = _ := by
      rw [rad_split x n (n + (n+n)) _ (fun z => blockMean z 0 n * tagB K α j (dropB n z))
          (mean_local n), rad_split x n (n+n) _ (tagB K α j) (mean_local n),
          mean_exp x hn, rad_prefix x (Nat.le_add_right n n) _ (tag_local K α j),
          tag_prob K α x j hj, sq, mul_assoc]

private lemma rad_diff (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (f g : SeqB → ℝ)
    (h : ∀ y, |f y - g y| ≤ 1) :
    |radExp x m f - radExp x m g| ≤ 1 - radProb x m (fun y => f y = g y) := by
  have hw (b : Bool) : 0 ≤ radWeight x b := by
    cases b <;> simp [radWeight, sgn] <;> linarith [hx.1, hx.2]
  rw [← rad_one x m]
  unfold radExp radProb
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  have hp : 0 ≤ ∏ i, radWeight x (y i) := Finset.prod_nonneg fun _ _ => hw _
  rw [← mul_sub, abs_mul, abs_of_nonneg hp, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hp
  by_cases heq : f (extendStream y) = g (extendStream y)
  · simp [heq]
  · simpa [heq] using h (extendStream y)

private lemma mean_bound (y : SeqB) (s n : ℕ) : |blockMean y s n| ≤ 1 := by
  have h : |∑ i ∈ Finset.range n, sgn (y (s+i))| ≤ (n : ℝ) := by
    have he (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp [he]
  rw [blockMean, abs_div, Nat.abs_cast]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (div_self_le_one _)

private lemma clip_bound (K : ℕ) (α : ℝ) (j : ℕ) (y : SeqB) :
    |uStat K α j y * levelCheck K α j y - uTilde K α j y * levelCheck K α j y| ≤ 1 := by
  have hu : uStat K α j y ≤ 1 := by
    apply (le_abs_self _).trans
    unfold uStat mu1 mu2
    rw [abs_mul]
    exact mul_le_one₀ (mean_bound _ _ _) (abs_nonneg _) (mean_bound _ _ _)
  have hd : |uStat K α j y - uTilde K α j y| ≤ 1 := by
    unfold uTilde
    rcases le_total (uStat K α j y) (16 / 4 ^ j) with h | h
    · simp [min_eq_left h]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      exact (sub_le_self _ (by positivity)).trans hu
  rw [← sub_mul, abs_mul, check_tag]
  unfold tagB
  split <;> simp [hd]

end P22Proof
open P22Proof


private lemma bias (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (j : ℕ) (hj : j ≤ levelsJ α) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |radExp x (mLevel K α j) (rhatJT K α j) - x ^ 2 * levelProbAt K α x j| ≤ 6 * α ^ 4 := by
  have hb : 0 < baseN0 K α := by
    refine Nat.mul_pos (by omega) (Nat.ceil_pos.mpr (Real.log_pos (one_lt_one_div ha ha')))
  rw [← unclipped_exp K α x j hj hb, abs_sub_comm]
  apply (rad_diff x hx _ _ _ (clip_bound K α j)).trans
  linarith only [clip_prob K hK α ha ha' j x hx]

private lemma tag_bounds (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) :
    levelCheck K α j y = 0 ∨
      (levelCheck K α j y = 1 ∧ ((1 : ℝ) / 2) ^ j <
        |blockMean y (mLevel K α j / 2) (4 ^ j * baseN0 K α)|) := by
  unfold levelCheck
  split
  next i hf =>
    by_cases h : i = j
    · subst i
      simp only [List.find?_range_eq_some, decide_eq_true_eq] at hf
      exact Or.inr ⟨if_pos rfl, hf.1⟩
    · exact Or.inl (if_neg h)
  next => exact Or.inl rfl

private lemma pos_agree {K j : ℕ} {α x : ℝ} (y : ℕ → Bool)
    (ha : |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hb : |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j)
    (hp : |blockMean y (mLevel K α j / 2) (4 ^ j * baseN0 K α) - x| ≤
      0.05 * ((1 : ℝ) / 2) ^ j) :
    max (rhatJT K α j y) 0 = rhatJT K α j y := by
  apply max_eq_left
  unfold rhatJT
  rcases tag_bounds K α j y with h | ⟨h, ht⟩
  · simp [h]
  rw [h, mul_one]
  refine le_min ?_ (by positivity)
  unfold uStat
  rw [abs_le] at ha hb hp
  have hd : 0 < ((1 : ℝ) / 2) ^ j := by positivity
  rcases lt_abs.mp ht with h1 | h1
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private lemma pos_prob (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 - 6 * α ^ 4 ≤ radProb x (mLevel K α j) (fun y =>
      max (rhatJT K α j y) 0 = rhatJT K α j y) := by
  let m := mLevel K α j
  have hm : m = 4 ^ j * baseN0 K α * 4 := by unfold m mLevel; ring
  have hq : m / 4 = 4 ^ j * baseN0 K α := by rw [hm, Nat.mul_div_cancel _ (by decide)]
  let A := fun y => |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j
  let B := fun y => |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j
  let P := fun y => |blockMean y (m / 2) (4 ^ j * baseN0 K α) - x| ≤
    0.05 * ((1 : ℝ) / 2) ^ j
  have hA : 1 - 2 * α ^ 4 ≤ radProb x m A := by
    unfold A mu1
    rw [show mLevel K α j / 4 = 4 ^ j * baseN0 K α from hq]
    exact RadTail.block K hK α ha ha' x hx m 0 j (by omega)
  have hB : 1 - 2 * α ^ 4 ≤ radProb x m B := by
    unfold B mu2
    rw [show mLevel K α j / 4 = 4 ^ j * baseN0 K α from hq]
    exact RadTail.block K hK α ha ha' x hx m (4 ^ j * baseN0 K α) j (by omega)
  have hP : 1 - 2 * α ^ 4 ≤ radProb x m P := by
    apply RadTail.block K hK α ha ha' x hx m (m / 2) j
    omega
  have hAB := RadTail.inter hx m A B
  have hABP := RadTail.inter hx m (fun y => A y ∧ B y) P
  refine le_trans ?_ (hABP.trans (P19.mono hx m ?_))
  · linarith only [hA, hB, hP, hAB]
  · exact fun y hy => pos_agree y hy.1.1 hy.1.2 hy.2


private lemma pos_bound (K : ℕ) (α : ℝ) (j : ℕ) (y : ℕ → Bool) :
    max (rhatJT K α j y) 0 ∈ Set.Icc (0 : ℝ) (16 / 4 ^ j) ∧
      |max (rhatJT K α j y) 0 - rhatJT K α j y| ≤ 1 := by
  have hlo : -1 ≤ uStat K α j y := by
    have h : |uStat K α j y| ≤ 1 := by
      unfold uStat mu1 mu2
      rw [abs_mul]
      exact mul_le_one₀ (mean_bound _ _ _) (abs_nonneg _) (mean_bound _ _ _)
    exact (abs_le.mp h).1
  have hp : (0:ℝ) ≤ 16 / 4 ^ j := by positivity
  have hy : rhatJT K α j y ∈ Set.Icc (-1 : ℝ) (16 / 4 ^ j) := by
    unfold rhatJT uTilde
    rcases tag_bounds K α j y with h | ⟨h, _⟩
    · rw [h, mul_zero]
      exact ⟨by norm_num, hp⟩
    rw [h, mul_one]
    exact ⟨le_min hlo (by linarith), min_le_right _ _⟩
  refine ⟨⟨le_max_right _ _, max_le hy.2 hp⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _)), sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith [hy.1])

private lemma correction (K : ℕ) (hK : 1000000 ≤ K) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    radExp x (mLevel K α j) (fun y => max (rhatJT K α j y) 0 - rhatJT K α j y) ≤
      6 * α ^ 4 := by
  have hd := rad_diff x hx (mLevel K α j) (fun y => max (rhatJT K α j y) 0)
    (rhatJT K α j) (fun y => (pos_bound K α j y).2)
  have hb := pos_prob K hK α ha ha' j x hx
  refine le_trans ?_ (show _ ≤ 6 * α ^ 4 from hd.trans (by linarith only [hb]))
  unfold radExp
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact le_abs_self _
namespace P24

variable {Ω : Type*} [Fintype Ω] {T : ℕ}

private lemma mgf (w X : Ω → ℝ) (hw : ∑ a, w a = 1)
    (hw0 : ∀ a, 0 ≤ w a) {B : ℝ} (hX : ∀ a, X a ∈ Set.Icc (0 : ℝ) B)
    {u t : ℝ} (hu : |u| = t) (ht : t * B ≤ 1) :
    ∑ a, w a * Real.exp (u * X a) ≤
      Real.exp ((u + t ^ 2 * B) * ∑ a, w a * X a) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  conv_rhs => rhs; rw [← hw]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  have hx := (hX a).1
  have hB := (hX a).2
  have hux : |u * X a| ≤ 1 := by
    rw [abs_mul, hu, abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hB (hu ▸ abs_nonneg u)).trans ht
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hux)).2
  have he2 : (u * X a)^2 ≤ t ^ 2 * B * X a := by
    rw [mul_pow, ← hu, sq_abs, mul_assoc, sq (X a)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hx) (sq_nonneg _)
  have hf : Real.exp (u * X a) ≤ (u + t ^ 2 * B) * X a + 1 := by
    linarith only [he, he2]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hf (hw0 a)

private lemma product_mgf (T : ℕ) (w X : Ω → ℝ) (hw : ∑ a, w a = 1)
    (hw0 : ∀ a, 0 ≤ w a) {B : ℝ} (hX : ∀ a, X a ∈ Set.Icc (0 : ℝ) B)
    {u t : ℝ} (hu : |u| = t) (ht : t * B ≤ 1)
    (M : ℝ) (hM : ∑ a, w a * X a = M) (hErr : t ^ 2 * B * (T * M) ≤ 1)
    (α : ℝ) (ha : 0 < α) :
    ∑ s : Fin T → Ω, (∏ i, w (s i)) *
      Real.exp (u * ((∑ i, X (s i)) - T * M) - (1 + 2 * Real.log (1 / α))) ≤ α ^ 2 := by
  let c := -u * (T * M) - (1 + 2 * Real.log (1 / α))
  calc
    _ = (∑ a, w a * Real.exp (u * X a)) ^ T * Real.exp c := by
      have h := Fintype.prod_sum (κ := fun _ : Fin T => Ω)
        (fun _ a => w a * Real.exp (u * X a))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      rw [h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc, ← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
      congr 2
      unfold c
      ring
    _ ≤ Real.exp ((u + t ^ 2 * B) * M) ^ T * Real.exp c := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) (Real.exp_nonneg _)
      · exact Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (Real.exp_nonneg _)
      · rw [← hM]
        exact mgf w X hw hw0 hX hu ht
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log (pow_pos ha 2),
        Real.exp_le_exp, Real.log_pow]
      unfold c
      rw [one_div, Real.log_inv]
      norm_num
      linarith only [hErr]
private lemma marginal23 {Ω : Type*} [Fintype Ω] {T : ℕ}
    (w g : Ω → ℝ) (hw : ∑ a, w a = 1) (t : Fin T) :
    ∑ s : Fin T → Ω, (∏ i, w (s i)) * g (s t) = ∑ a, w a * g a := by
  let h (i : Fin T) (a : Ω) := w a * if i = t then g a else 1
  calc
    _ = ∑ s : Fin T → Ω, ∏ i, h i (s i) := by
      apply Finset.sum_congr rfl
      intro s _
      unfold h
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
    _ = ∏ i, ∑ a, h i a := (Fintype.prod_sum (κ := fun _ => Ω) h).symm
    _ = ∑ a, w a * g a := by
      rw [Finset.prod_eq_single t]
      · simp [h]
      · intro i _ hi
        simp [h, hi, hw]
      · simp

private lemma mean23 {Ω : Type*} [Fintype Ω] {T : ℕ} (hT : 0 < T)
    (w g : Ω → ℝ) (hw : ∑ a, w a = 1) :
    ∑ s : Fin T → Ω, (∏ i, w (s i)) * ((∑ t, g (s t)) / T) = ∑ a, w a * g a := by
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [marginal23 w g hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have ht : (T : ℝ) ≠ 0 := by positivity
  field_simp

private lemma tail_cover {D t γ X Y M a : ℝ} (ht : 0 ≤ t)
    (htD : t * D = γ) (ha : 0 < a) (hXY : Y ≤ X) {b R : ℝ}
    (hMR : |M - R| ≤ b) :
    1 ≤ (if |Y - R| ≤ D + a + b then (1 : ℝ) else 0) +
         Real.exp (t * (X - M) - γ) + Real.exp (-t * (X - M) - γ) + (X - Y) / a := by
  have h1 := Real.exp_nonneg (t * (X - M) - γ)
  have h2 := Real.exp_nonneg (-t * (X - M) - γ)
  have h3 := div_nonneg (sub_nonneg.mpr hXY) ha.le
  split
  · linarith
  next h =>
    by_cases he : a ≤ X - Y
    · linarith only [h1, h2, (le_div_iff₀ ha).mpr (by simpa using he : 1 * a ≤ X - Y)]
    have he' : D < |X - M| := by
      by_contra! hx
      apply h
      rw [abs_le] at hMR hx ⊢
      constructor <;> linarith
    rcases lt_abs.mp he' with hp | hn
    · have h := mul_le_mul_of_nonneg_left hp.le ht
      have hh : 1 ≤ Real.exp (t * (X - M) - γ) := Real.one_le_exp_iff.mpr (by linarith)
      linarith
    · have h := mul_le_mul_of_nonneg_left hn.le ht
      have hh : 1 ≤ Real.exp (-t * (X - M) - γ) := Real.one_le_exp_iff.mpr (by linarith)
      linarith

private lemma finite_tail (hT : 0 < (T : ℝ)) (α M R b B : ℝ) (ha : 0 < α) (hB : 0 < B)
    (w X Y : Ω → ℝ) (hw : ∑ a, w a = 1) (hw0 : ∀ a, 0 ≤ w a)
    (hX : ∀ a, X a ∈ Set.Icc (0 : ℝ) B) (hY : ∀ a, Y a ≤ X a)
    (hM : ∑ a, w a * X a = M) (hMR : |M - R| ≤ b)
    (hXY : ∑ a, w a * (X a - Y a) ≤ 6 * α ^ 4) :
    1 - 8 * α ^ 2 ≤
      ∑ s : Fin T → Ω, (∏ i, w (s i)) *
        (if |(∑ i, Y (s i)) / T - R| ≤
          (1 + 2 * Real.log (1 / α)) * (Real.sqrt (B * (T * M)) + B) / T + α ^ 2 + b
        then 1 else 0) := by
  have hM0 : 0 ≤ M := by
    rw [← hM]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (hX a).1
  let L := Real.sqrt (B * (T * M)) + B
  have hL : 0 < L := by unfold L; positivity
  let t := L⁻¹
  have ht : 0 ≤ t := (inv_pos.mpr hL).le
  have htB : t * B ≤ 1 := by
    rw [show t = L⁻¹ from rfl, inv_mul_le_iff₀ hL, mul_one]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hErr : t ^ 2 * B * (T * M) ≤ 1 := by
    have hs : B * (T * M) ≤ L ^ 2 := by
      have h := Real.sq_sqrt (show 0 ≤ B * (T * M) by positivity)
      exact h.ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hB.le) _)
    rw [show t = L⁻¹ from rfl, inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity : 0 < L^2),
      mul_one]
    exact hs
  let γ := 1 + 2 * Real.log (1 / α)
  let W (s : Fin T → Ω) := ∏ i, w (s i)
  let F (u : ℝ) (s : Fin T → Ω) := Real.exp (u * ((∑ i, X (s i)) - T * M) - γ)
  let Z (s : Fin T → Ω) := ((∑ i, (X (s i) - Y (s i))) / T) / α ^ 2
  have hw1 : ∑ s, W s = 1 := by
    unfold W
    rw [← Fintype.prod_sum (κ := fun _ : Fin T => Ω) (fun _ => w)]
    simp only [hw, Finset.prod_const_one]
  have hZ : ∑ s, W s * Z s ≤ 6 * α ^ 2 := by
    unfold Z W
    simp only [← mul_div_assoc _ _ (α ^ 2), ← Finset.sum_div _ _ (α ^ 2)]
    rw [mean23 (by exact_mod_cast hT : 0 < T) w (fun a => X a - Y a) hw]
    rw [div_le_iff₀ (by positivity : 0 < α ^ 2)]
    linarith only [hXY]
  have hF (u : ℝ) (hu : |u| = t) : ∑ s, W s * F u s ≤ α ^ 2 :=
    product_mgf T w X hw hw0 hX hu htB M hM hErr α ha
  rw [sub_le_iff_le_add]
  have hsum : ∑ s, W s * F t s + ∑ s, W s * F (-t) s + ∑ s, W s * Z s ≤ 8 * α ^ 2 := by
    linarith only [hF t (abs_of_nonneg ht), hF (-t) (by rw [abs_neg, abs_of_nonneg ht]), hZ]
  refine le_trans ?_ (add_le_add le_rfl hsum)
  conv_lhs => rw [← hw1]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  change W s ≤ W s * _ + (W s * F t s + W s * F (-t) s + W s * Z s)
  rw [← mul_add, ← mul_add, ← mul_add, ← add_assoc, ← add_assoc]
  apply le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => hw0 _)
  have hD : (t * T) * (γ * L / T) = γ := by
    unfold t
    field_simp
  have hs : (∑ i, Y (s i)) / T ≤ (∑ i, X (s i)) / T :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hY (s i)) hT.le
  have hf := tail_cover (mul_nonneg ht hT.le) hD (by positivity : 0 < α ^ 2) hs hMR
  have hpos : t * T * ((∑ i, X (s i)) / T - M) = t * ((∑ i, X (s i)) - T * M) := by
    field_simp
  rw [neg_mul, hpos, ← neg_mul, ← sub_div, ← Finset.sum_sub_distrib] at hf
  exact hf

private lemma level_scale (j : ℕ) {α : ℝ} (ha : 0 < α) :
    (16 / (4 : ℝ) ^ j) / tLevel α j ≤ 16 * α ^ 2 := by
  have ht : (0 : ℝ) < tLevel α j := by
    have h : 0 < tLevel α j := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast h
  rw [div_le_iff₀ ht]
  calc
    _ = (16 * α ^ 2) * ((α ^ 2)⁻¹ / 4 ^ j) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

private lemma radius {α M R B T : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hB : 0 < B) (hT : 0 < T) (hBT : B / T ≤ 16 * α ^ 2)
    (hMR : |M - R| ≤ 12 * α ^ 2) :
    (1 + 2 * Real.log (1 / α)) * (Real.sqrt (B * (T * M)) + B) / T + α ^ 2 + 12 * α ^ 2 ≤
      100 * (1 + Real.log (1 / α)) ^ 1 * (α * Real.sqrt R + α ^ 2) := by
  have hlog := Real.log_pos (one_lt_one_div ha ha')
  have hm : Real.sqrt M ≤ Real.sqrt R + 4 * α := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [(abs_le.mp hMR).2, Real.sq_sqrt hR, sq_nonneg α,
      mul_nonneg ha.le (Real.sqrt_nonneg R)]
  have hb : Real.sqrt (B / T) ≤ 4 * α :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hBT]⟩
  have he : Real.sqrt (B * (T * M)) / T = Real.sqrt (B / T) * Real.sqrt M := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hT.le, ← Real.sqrt_div (by positivity)]
    rw [Real.sqrt_sq hT.le]
    congr 1
    field_simp
  have hL : (Real.sqrt (B * (T * M)) + B) / T ≤
      4 * α * (Real.sqrt R + 4 * α) + 16 * α ^ 2 := by
    rw [add_div, he]
    exact add_le_add (mul_le_mul hb hm (Real.sqrt_nonneg M) (by positivity)) hBT
  rw [mul_div_assoc, pow_one]
  have h := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 1 + 2 * Real.log (1 / α))
  have hp := mul_nonneg ha.le (Real.sqrt_nonneg R)
  linarith only [h, hp, sq_nonneg α, mul_nonneg hlog.le hp, mul_nonneg hlog.le (sq_nonneg α)]

end P24
namespace P24

private lemma mean_upper {N m : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ)
    (g : (ℕ → Bool) → ℝ) (f : Fin N → ℝ) (b : ℝ)
    (hg : ∀ i, radExp (v i) m g ≤ f i + b) :
    (∑ z : Fin N × (Fin m → Bool),
        ((1 : ℝ) / N * ∏ a, radWeight (v z.1) (z.2 a)) * g (extendStream z.2)) ≤
      (∑ i, f i) / N + b := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum]
  change 1 / (N : ℝ) * (∑ i, radExp (v i) m g) ≤ _
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hg i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (N : ℝ))).trans_eq ?_
  field_simp

private lemma mean_bias {N m : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ)
    (g : (ℕ → Bool) → ℝ) (f : Fin N → ℝ) (b : ℝ)
    (hg : ∀ i, |radExp (v i) m g - f i| ≤ b) :
    |(∑ z : Fin N × (Fin m → Bool),
        ((1 : ℝ) / N * ∏ a, radWeight (v z.1) (z.2 a)) * g (extendStream z.2)) -
      (∑ i, f i) / N| ≤ b := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum]
  change |1 / (N : ℝ) * (∑ i, radExp (v i) m g) - (∑ i, f i) / N| ≤ _
  rw [one_div, inv_mul_eq_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hg i
  simpa [mul_comm] using h

end P24

open P24 in
private lemma level15 (K : ℕ) (hK : 1000000 ≤ K) :
    ∀ α : ℝ, 0 < α → α < 1 →
      ∀ (N : ℕ), 1 ≤ N → ∀ v : Fin N → ℝ, (∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ j ≤ levelsJ α,
          1 - 100 * α ^ 2 ≤ rhatLevelProb K α v j (fun r =>
            |r - rTrue K α v j| ≤
              100 * (1 + Real.log (1 / α)) ^ 1 * (α * Real.sqrt (rTrue K α v j) + α ^ 2)) := by
  classical
  intro α ha ha' N hN v hv j hj
  let m := mLevel K α j
  let Ω := Fin N × (Fin m → Bool)
  let w (z : Ω) := (1 : ℝ) / N * ∏ a, radWeight (v z.1) (z.2 a)
  let Y (z : Ω) := rhatJT K α j (extendStream z.2)
  let X (z : Ω) := max (Y z) 0
  let M := ∑ z, w z * X z
  let R := rTrue K α v j
  let B := 16 / (4 : ℝ) ^ j
  have hB : 0 < B := by unfold B; positivity
  have ht : 0 < tLevel α j := Nat.ceil_pos.mpr (by positivity)
  have hT : (0 : ℝ) < tLevel α j := by exact_mod_cast ht
  have hw : ∑ z, w z = 1 := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, RadTail.total, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hw0 (z : Ω) : 0 ≤ w z :=
    mul_nonneg (by positivity) (RadTail.prod_nonneg (hv z.1) z.2)
  have hX (z : Ω) : X z ∈ Set.Icc (0 : ℝ) B := (pos_bound K α j (extendStream z.2)).1
  have hY (z : Ω) : Y z ≤ X z := le_max_left _ _
  have hM : 0 ≤ M := Finset.sum_nonneg fun z _ => mul_nonneg (hw0 z) (hX z).1
  have hR : 0 ≤ R := by
    unfold R rTrue
    refine div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_) (by positivity)
    unfold levelProbAt radProb
    refine Finset.sum_nonneg fun y _ => mul_nonneg (RadTail.prod_nonneg (hv i) y) ?_
    split <;> norm_num
  have hXY : ∑ z, w z * (X z - Y z) ≤ 6 * α ^ 4 := by
    have h := mean_upper (m := m) hN v (fun y => max (rhatJT K α j y) 0 - rhatJT K α j y)
      (fun _ => 0) (6 * α ^ 4) fun i => by
        rw [zero_add]
        exact correction K hK α ha ha' j (v i) (hv i)
    simp only [Finset.sum_const_zero, zero_div, zero_add] at h
    exact h
  have hMR : |M - R| ≤ 12 * α ^ 2 := by
    have hb : |(∑ z, w z * Y z) - R| ≤ 6 * α ^ 4 :=
      mean_bias (m := m) hN v (rhatJT K α j) (fun i => v i ^ 2 * levelProbAt K α (v i) j)
        _ fun i => bias K hK α ha ha' j hj (v i) (hv i)
    have hle : (∑ z, w z * Y z) ≤ M :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY z) (hw0 z)
    simp only [mul_sub, Finset.sum_sub_distrib] at hXY
    change M - _ ≤ _ at hXY
    have ha4 : α ^ 4 ≤ α ^ 2 := pow_le_pow_of_le_one ha.le ha'.le (by decide)
    rw [abs_le] at hb ⊢
    constructor <;> linarith only [hXY, hb, hle, ha4, sq_nonneg α]
  have htail := finite_tail hT α M R (12 * α ^ 2) B ha hB w X Y hw hw0 hX hY rfl hMR hXY
  have hr := radius ha ha' hR hM hB hT (level_scale j ha) hMR
  refine le_trans (by linarith only [sq_nonneg α] : 1 - 100 * α ^ 2 ≤ 1 - 8 * α ^ 2)
    (htail.trans ?_)
  unfold rhatLevelProb
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun i _ => hw0 (s i))
  split
  next h =>
    have hh : |rhatLevel K α j s - rTrue K α v j| ≤
        100 * (1 + Real.log (1 / α)) ^ 1 * (α * Real.sqrt (rTrue K α v j) + α ^ 2) :=
      h.trans hr
    exact le_of_eq (if_pos hh).symm
  next =>
    split <;> norm_num

open PauliPureTomo
namespace Mass15

private lemma observed (K : ℕ) (β x : ℝ) :
    (∑ j : Fin (levelsJ β + 1), levelProbAt K β x j.val) =
      radProb x (levelLen K β) (fun y => levelOf K β y ≤ levelsJ β) := by
  classical
  rw [Fin.sum_univ_eq_sum_range (levelProbAt K β x)]
  unfold levelProbAt radProb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← Finset.mul_sum]
  congr 1
  by_cases h : levelOf K β (extendStream y) ≤ levelsJ β
  · rw [if_pos h, Finset.sum_eq_single_of_mem (levelOf K β (extendStream y))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h)), if_pos rfl]
    exact fun i _ hi => if_neg (Ne.symm hi)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have hi₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [if_neg (show levelOf K β (extendStream y) ≠ i by omega)]

private lemma final_threshold {β : ℝ} (hb : 0 < β) :
    ((1 : ℝ) / 2) ^ levelsJ β ≤ β := by
  rw [div_pow, one_pow, one_div_le (by positivity) hb, ← Real.rpow_natCast,
    ← Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
  exact Nat.le_ceil _

private lemma selected {K : ℕ} {β x : ℝ} (hb : 0 < β) (hx : 2 * β < |x|)
    (y : ℕ → Bool) (h : |blockMean y 0 (4 ^ levelsJ β * baseN0 K β) - x| ≤
      0.05 * ((1 : ℝ) / 2) ^ levelsJ β) : levelOf K β y ≤ levelsJ β := by
  unfold levelOf
  split
  next j hf =>
    have hm := List.mem_of_find?_eq_some hf
    simpa only [List.mem_range, Nat.lt_succ_iff] using hm
  next hf =>
    simp only [List.find?_range_eq_none, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hf
    have ha := abs_sub_abs_le_abs_sub x (blockMean y 0 (4 ^ levelsJ β * baseN0 K β))
    rw [abs_sub_comm] at ha
    exfalso
    linarith only [hx, hb, h, ha, hf (levelsJ β) (by omega), final_threshold hb]

private lemma bounds (β : ℝ) (hb : 0 < β) (hb1 : β < 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let p := ∑ j : Fin (levelsJ β + 1), levelProbAt 1000000 β x j.val
    x ^ 2 * p ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 2 * p + 10 * β ^ 2 := by
  classical
  dsimp only
  rw [observed]
  let p := radProb x (levelLen 1000000 β) (fun y => levelOf 1000000 β y ≤ levelsJ β)
  have hp0 : 0 ≤ p := by
    unfold p radProb
    refine Finset.sum_nonneg fun y _ => mul_nonneg (RadTail.prod_nonneg hx y) ?_
    split <;> norm_num
  have hp1 : p ≤ 1 := by
    unfold p radProb
    conv_rhs => rw [← RadTail.total x (levelLen 1000000 β)]
    refine Finset.sum_le_sum fun y _ => ?_
    split <;> simp [RadTail.prod_nonneg hx y]
  refine ⟨mul_le_of_le_one_right (sq_nonneg _) hp1, ?_⟩
  by_cases h : 2 * β < |x|
  · have hp : 1 - 2 * β ^ 4 ≤ p := by
      refine (RadTail.block 1000000 le_rfl β hb hb1 x hx (levelLen 1000000 β) 0
        (levelsJ β) (by simp [levelLen])).trans (P19.mono hx _ ?_)
      exact fun y hy => selected hb h y hy
    have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx.1, hx.2]
    have hh := mul_le_of_le_one_left (sub_nonneg.mpr hp1) hx2
    change x ^ 2 ≤ x ^ 2 * p + 10 * β ^ 2
    linarith only [hh, hp, sq_nonneg β, show β ^ 4 ≤ β ^ 2 from
      pow_le_pow_of_le_one hb.le hb1.le (by decide)]
  · have hx2 := pow_le_pow_left₀ (abs_nonneg x) (not_lt.mp h) 2
    rw [sq_abs] at hx2
    change x ^ 2 ≤ x ^ 2 * p + 10 * β ^ 2
    linarith only [hx2, sq_nonneg β, mul_nonneg (sq_nonneg x) hp0]

lemma mass {N : ℕ} (β : ℝ) (hb : 0 < β) (hb1 : β < 1) (hN : 1 ≤ N) (v : Fin N → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ j : Fin (levelsJ β + 1), 0 ≤ rTrue 1000000 β v j.val) ∧
    (∑ j : Fin (levelsJ β + 1), rTrue 1000000 β v j.val) ≤ (∑ i, v i ^ 2) / N ∧
    (∑ i, v i ^ 2) / N ≤ (∑ j : Fin (levelsJ β + 1), rTrue 1000000 β v j.val) + 10 * β ^ 2 := by
  classical
  constructor
  · intro j
    unfold rTrue
    refine div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_) (by positivity)
    unfold levelProbAt radProb
    refine Finset.sum_nonneg fun y _ => mul_nonneg (RadTail.prod_nonneg (hv i) y) ?_
    split <;> norm_num
  · have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    let q (i : Fin N) := v i ^ 2 * ∑ j : Fin (levelsJ β + 1), levelProbAt 1000000 β (v i) j.val
    have hs : (∑ j : Fin (levelsJ β + 1), rTrue 1000000 β v j.val) = (∑ i, q i) / N := by
      unfold rTrue q
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [hs]
    constructor
    · exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => (bounds β hb hb1 (v i) (hv i)).1) hn.le
    · have he : (∑ i, v i ^ 2) ≤ ∑ i, (q i + 10 * β ^ 2) :=
        Finset.sum_le_sum fun i _ => (bounds β hb hb1 (v i) (hv i)).2
      refine (div_le_div_of_nonneg_right he hn.le).trans_eq ?_
      rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']

end Mass15


open PauliPureTomo
namespace Num15

-- Passing from base two to natural logarithms, with the ceiling and the zero level included.
private lemma level_count (β : ℝ) (hβ : 0 < β) (h1 : β < 1) :
    (levelsJ β : ℝ) + 1 ≤ 2 * (1 + Real.log (1 / β)) := by
  have hi := (one_le_div hβ).mpr h1.le
  have hceil := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hi)
  have hlog : Real.logb 2 (1 / β) ≤ 2 * Real.log (1 / β) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    have ht : 1 ≤ 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_right ht (Real.log_nonneg hi)]
  unfold levelsJ
  linarith only [hceil, hlog]

-- One dyadic step beyond the logarithm suffices at the largest level.
private lemma level_scale (β : ℝ) (hβ : 0 < β) (h1 : β < 1) {j : ℕ}
    (hj : j ≤ levelsJ β) : (4 : ℝ) ^ j ≤ 4 * (β ^ 2)⁻¹ := by
  have hpow : (2 : ℝ) ^ j ≤ 2 * (1 / β) := by
    have hle : (j : ℝ) ≤ Real.logb 2 (1 / β) + 1 := by
      exact (Nat.cast_le.mpr hj).trans (Nat.ceil_lt_add_one
        (Real.logb_nonneg (by norm_num) ((one_le_div hβ).mpr h1.le))).le
    rw [← Real.rpow_natCast 2 j]
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle).trans
    rw [Real.rpow_add (by norm_num), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), mul_comm]
  calc
    (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    _ ≤ (2 * (1 / β)) ^ 2 := pow_le_pow_left₀ (by positivity) hpow 2
    _ = _ := by ring

private lemma level_cost (β : ℝ) (hβ : 0 < β) (h1 : β < 1) {j : ℕ}
    (hj : j ≤ levelsJ β) :
    ((tLevel β j * mLevel 1000000 β j : ℕ) : ℝ) ≤
      20000000 * (β ^ 2)⁻¹ * (1 + Real.log (1 / β)) := by
  have hlog := Real.log_nonneg ((one_le_div hβ).mpr h1.le)
  have ht : (tLevel β j : ℝ) * 4 ^ j ≤ 5 * (β ^ 2)⁻¹ := by
    have hh : (tLevel β j : ℝ) ≤ (β ^ 2)⁻¹ / 4 ^ j + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 4 ^ j)).trans
    rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul]
    linarith only [level_scale β hβ h1 hj]
  have hm : (baseN0 1000000 β : ℝ) ≤ 1000000 * (1 + Real.log (1 / β)) := by
    unfold baseN0
    push_cast
    linarith only [Nat.ceil_lt_add_one hlog]
  rw [Nat.cast_mul, mLevel, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ (5 * (β ^ 2)⁻¹) * (4 * (1000000 * (1 + Real.log (1 / β)))) := by
      exact mul_le_mul ht (mul_le_mul_of_nonneg_left hm (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by ring

private lemma total_cost (β : ℝ) (hβ : 0 < β) (h1 : β < 1) :
    ((∑ j : Fin (levelsJ β + 1), (tLevel β j.val * mLevel 1000000 β j.val : ℕ) : ℕ) : ℝ) ≤
      40000000 * (β ^ 2)⁻¹ * (1 + Real.log (1 / β)) ^ 2 := by
  have hlog := Real.log_nonneg ((one_le_div hβ).mpr h1.le)
  rw [Nat.cast_sum]
  apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => level_cost β hβ h1
    (Nat.le_of_lt_succ j.isLt))).trans
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right (level_count β hβ h1) (by positivity)).trans
  exact le_of_eq (by ring)

-- Shrink the target accuracy by two powers of the log to absorb the error
-- accumulated over levels. The sample bound gains four powers from β⁻².
lemma choose : ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      200 * ((levelsJ β : ℝ) + 1) * (1 + Real.log (1 / β)) * β ≤ α ∧
      ((∑ j : Fin (levelsJ β + 1), (tLevel β j.val * mLevel 1000000 β j.val : ℕ) : ℕ) : ℝ) ≤
        C * (1 / α ^ 2) * (1 + Real.log (1 / α)) ^ k := by
  refine ⟨40000000 * (2 ^ 20) ^ 2 * 21 ^ 2, 6, by positivity, ?_⟩
  intro α hα hα1
  let L := 1 + Real.log (1 / α)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hα).mpr hα1.le))
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let β := α / (2 ^ 20 * L ^ 2)
  have hβ : 0 < β := by unfold β; positivity
  have hβ1 : β < 1 := by
    have hd : (1 : ℝ) ≤ 2 ^ 20 * L ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)
    exact (div_lt_one (by positivity : 0 < 2 ^ 20 * L ^ 2)).mpr (hα1.trans_le hd)
  have hlβ : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ).mpr hβ1.le)
  have hlog : 1 + Real.log (1 / β) ≤ 21 * L := by
    have he : 1 / β = (1 / α) * (2 ^ 20 * L ^ 2) := by unfold β; field_simp
    rw [he, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    have hdef : L = 1 + Real.log (1 / α) := rfl
    linarith only [Real.log_two_lt_d9, hL, hdef, Real.log_le_sub_one_of_pos hLp]
  refine ⟨β, hβ, hβ1, ?_, ?_⟩
  · have hj : (levelsJ β : ℝ) + 1 ≤ 42 * L := by
      linarith only [level_count β hβ hβ1, hlog]
    calc
      _ ≤ 200 * (42 * L) * (21 * L) * β := by gcongr
      _ ≤ 2 ^ 20 * L ^ 2 * β := by
        apply mul_le_mul_of_nonneg_right _ hβ.le
        linarith only [sq_nonneg L]
      _ = α := mul_div_cancel₀ _ (by positivity)
  · apply (total_cost β hβ hβ1).trans
    calc
      _ ≤ 40000000 * (β ^ 2)⁻¹ * (21 * L) ^ 2 := by gcongr
      _ = 40000000 * (2 ^ 20) ^ 2 * 21 ^ 2 * (1 / α ^ 2) * L ^ 6 := by
        unfold β
        field_simp

end Num15


namespace Agg15

open scoped Classical

lemma rootClose (U V α : ℝ) (hV : 0 ≤ V) (ha : 0 ≤ α)
    (h : |U - V| ≤ α / 2 * (Real.sqrt V + α)) :
    |Real.sqrt U - Real.sqrt V| ≤ α := by
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp h
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    apply (Real.sqrt_le_left (by positivity)).mpr
    linarith only [hu, Real.sq_sqrt hV, mul_nonneg ha (Real.sqrt_nonneg V), sq_nonneg α]
  · rcases le_total (Real.sqrt V) α with hsmall | hlarge
    · exact (sub_le_self _ (Real.sqrt_nonneg U)).trans hsmall
    · apply sub_le_comm.mpr
      apply Real.le_sqrt_of_sq_le
      linarith only [hl, Real.sq_sqrt hV, mul_le_mul_of_nonneg_left hlarge ha]

lemma errorBounds (n L β α : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ L) (hb : 0 < β)
    (h : 200 * n * L * β ≤ α) (ha : α < 1) :
    0 ≤ α ∧ 2 / 3 ≤ 1 - n * (100 * β ^ 2) ∧
    ∀ v : ℝ, 0 ≤ v →
      n * (100 * L * (β * v + β ^ 2)) + 10 * β ^ 2 ≤ α / 2 * (v + α) := by
  have hn' : 0 ≤ n := by linarith
  have hnβ : β ≤ n * β := by linarith only [mul_le_mul_of_nonneg_right hn hb.le]
  have hLβ : n * β ≤ n * L * β := by
    linarith only [mul_le_mul_of_nonneg_right hL (mul_nonneg hn' hb.le)]
  have hα : 0 ≤ α := by linarith only [h, hnβ, hLβ, hb]
  have hβ : 200 * β ≤ α := by linarith only [h, hnβ, hLβ]
  refine ⟨hα, ?_, ?_⟩
  · have hsmall : n * β ≤ 1 / 200 := by linarith only [h, hLβ, ha]
    have hbsmall : β ≤ 1 / 200 := hnβ.trans hsmall
    linarith only [mul_le_mul hsmall hbsmall hb.le (by norm_num)]
  · intro v hv
    have h₁ := mul_le_mul_of_nonneg_right h hv
    have h₂ := mul_le_mul_of_nonneg_right h hb.le
    have h₃ := mul_le_mul_of_nonneg_right hβ hb.le
    have h₄ := mul_le_mul_of_nonneg_right hβ hα
    linarith only [h₁, h₂, h₃, h₄, sq_nonneg α]

lemma prodLower {J : Type} (p : J → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hp : ∀ j, 0 ≤ p j) (hlo : ∀ j, 1 - ε ≤ p j) (hhi : ∀ j, p j ≤ 1)
    (S : Finset J) : 1 - (S.card : ℝ) * ε ≤ ∏ j ∈ S, p j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ p j * (1 - S.card * ε) := by
        linarith only [hlo j, mul_le_mul_of_nonneg_right (hhi j)
          (mul_nonneg (Nat.cast_nonneg S.card) hε)]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (hp j)

lemma sumBound {J : Type} [Fintype J] [DecidableEq J] (Y R : J → ℝ) (V β L : ℝ)
    (hR : ∀ j, 0 ≤ R j) (hV : (∑ j, R j) ≤ V) (hV' : V ≤ (∑ j, R j) + 10 * β ^ 2)
    (hb : 0 < β) (hL : 1 ≤ L)
    (hY : ∀ j, |Y j - R j| ≤ 100 * L * (β * Real.sqrt (R j) + β ^ 2)) :
    |(∑ j, Y j) - V| ≤
      (Fintype.card J : ℝ) * (100 * L * (β * Real.sqrt V + β ^ 2)) + 10 * β ^ 2 := by
  have hL' : 0 ≤ L := by linarith
  apply (abs_sub_le _ (∑ j, R j) _).trans
  apply add_le_add
  · rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : J, 100 * L * (β * Real.sqrt V + β ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hj : R j ≤ V :=
          (Finset.single_le_sum (f := R) (fun i _ => hR i) (Finset.mem_univ j)).trans hV
        apply (hY j).trans
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj) hb.le) _)
          (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [abs_of_nonpos (sub_nonpos.mpr hV)]
    linarith only [hV']

lemma aggregate {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (Ω : J → Type) [∀ j, Fintype (Ω j)]
    (w X : ∀ j, Ω j → ℝ) (hw : ∀ j s, 0 ≤ w j s) (hm : ∀ j, ∑ s, w j s = 1)
    (R : J → ℝ) (V β α L : ℝ) (hR : ∀ j, 0 ≤ R j) (hV : (∑ j, R j) ≤ V)
    (hV' : V ≤ (∑ j, R j) + 10 * β ^ 2) (hb : 0 < β) (hL : 1 ≤ L) (ha : α < 1)
    (hb' : 200 * (Fintype.card J : ℝ) * L * β ≤ α)
    (h : ∀ j, 1 - 100 * β ^ 2 ≤ ∑ s, w j s *
      (if |X j s - R j| ≤ 100 * L * (β * Real.sqrt (R j) + β ^ 2) then (1 : ℝ) else 0)) :
    (2 / 3 : ℝ) ≤ ∑ s : ∀ j, Ω j, (∏ j, w j (s j)) *
      (if |Real.sqrt (∑ j, X j (s j)) - Real.sqrt V| ≤ α then (1 : ℝ) else 0) := by
  have hn : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  obtain ⟨hα, hprob, hdet⟩ := errorBounds (Fintype.card J) L β α hn hL hb hb' ha
  have hv : 0 ≤ V := (Finset.sum_nonneg (fun j _ => hR j)).trans hV
  let G := fun (j : J) (s : Ω j) => |X j s - R j| ≤ 100 * L * (β * Real.sqrt (R j) + β ^ 2)
  let g := fun (j : J) (s : Ω j) => w j s * (if G j s then (1 : ℝ) else 0)
  let p := fun (j : J) => ∑ s, g j s
  have hp0 (j : J) : 0 ≤ p j := by
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (hw j s)
    split <;> norm_num
  have hp1 (j : J) : p j ≤ 1 := by
    apply le_trans _ (hm j).le
    apply Finset.sum_le_sum
    intro s _
    exact mul_le_of_le_one_right (hw j s) (by split <;> norm_num)
  calc
    _ ≤ 1 - (Fintype.card J : ℝ) * (100 * β ^ 2) := hprob
    _ ≤ ∏ j, p j := by
      simpa only [Finset.card_univ] using
        prodLower p (100 * β ^ 2) (by positivity) hp0 h hp1 Finset.univ
    _ = ∑ s : ∀ j, Ω j, ∏ j, g j (s j) := Fintype.prod_sum (κ := Ω) g
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hg : ∀ j, G j (s j)
      · have hgood := rootClose (∑ j, X j (s j)) V α hv hα
          ((sumBound (fun j => X j (s j)) R V β L hR hV hV' hb hL hg).trans
            (hdet _ (Real.sqrt_nonneg V)))
        rw [if_pos hgood, mul_one]
        apply le_of_eq
        exact Finset.prod_congr rfl fun j _ => by simp only [g, if_pos (hg j), mul_one]
      · obtain ⟨j, hj⟩ := not_forall.mp hg
        have hzero : g j (s j) = 0 := by simp only [g, if_neg hj, mul_zero]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero]
        exact mul_nonneg (Finset.prod_nonneg fun i _ => hw i (s i)) (by split <;> norm_num)

end Agg15


set_option autoImplicit false
open PauliPureTomo
namespace Reindex15
open scoped Classical

abbrev U (J : Type) (T : J → ℕ) (N : ℕ) := ∀ j : J, Fin (T j) → Fin N
abbrev D (J : Type) (T m : J → ℕ) := Σ j : J, Fin (T j) × Fin (m j)
abbrev S (J : Type) (T m : J → ℕ) (N : ℕ) :=
  ∀ j : J, Fin (T j) → Fin N × (Fin (m j) → Bool)

/-- A random choice of coordinates and a flat array of bits are equivalent
to a family of per-level trials carrying both the index and its observations. -/
private def pack (J : Type) (T m : J → ℕ) (N : ℕ) :
    (U J T N × (D J T m → Bool)) ≃ S J T m N where
  toFun p j t := (p.1 j t, fun a => p.2 ⟨j,t,a⟩)
  invFun s := (fun j t => (s j t).1, fun d => (s d.1 d.2.1).2 d.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_factor (N : ℕ) (J : Type) [Fintype J] [DecidableEq J] (T : J → ℕ) :
    1 / (Fintype.card (U J T N) : ℝ) = ∏ j : J, ∏ _t : Fin (T j), 1 / (N : ℝ) := by
  unfold U
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_prod, Nat.cast_pow, one_div,
    Finset.prod_const, Finset.card_univ, inv_pow, Finset.prod_inv_distrib]

private lemma weight {N : ℕ} {J : Type} [Fintype J] [DecidableEq J] {T m : J → ℕ}
    (v : Fin N → ℝ) (u : U J T N) (o : D J T m → Bool) :
    (1 / (Fintype.card (U J T N) : ℝ)) *
      (∏ i : D J T m, radWeight (v (u i.1 i.2.1)) (o i)) =
      ∏ j, levelWeight v (pack J T m N (u,o) j) := by
  rw [card_factor, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  rfl

lemma reindex {N : ℕ} (J : Type) [Fintype J] [DecidableEq J] (T m : J → ℕ)
    (v : Fin N → ℝ) (F : S J T m N → ℝ) :
    (∑ u : U J T N, (1 / (Fintype.card (U J T N) : ℝ)) *
      ∑ o : D J T m → Bool, (∏ i : D J T m, radWeight (v (u i.1 i.2.1)) (o i)) *
        F (fun j t => (u j t, fun a => o ⟨j,t,a⟩))) =
    ∑ s : S J T m N, (∏ j, levelWeight v (s j)) * F s := by
  rw [← Equiv.sum_comp (pack J T m N) (fun s => (∏ j, levelWeight v (s j)) * F s),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← mul_assoc, weight v u o]
  rfl

lemma mass {N T m : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    ∑ s : Fin T → Fin N × (Fin m → Bool), levelWeight v s = 1 := by
  have hrad (x : ℝ) : ∑ y : Fin m → Bool, ∏ a, radWeight x (y a) = 1 := by
    have hb : ∑ b, radWeight x b = 1 := by
      norm_num [Fintype.sum_bool, radWeight, sgn]
      ring
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool) (fun _ => radWeight x)]
    simp only [hb, Finset.prod_const_one]
  let Ω := Fin N × (Fin m → Bool)
  let w (z : Ω) := (1 : ℝ) / N * ∏ a, radWeight (v z.1) (z.2 a)
  have hw : ∑ z, w z = 1 := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, hrad, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  change ∑ s : Fin T → Ω, ∏ i, w (s i) = 1
  rw [← Fintype.prod_sum (κ := fun _ : Fin T => Ω) (fun _ => w)]
  simp only [hw, Finset.prod_const_one]

end Reindex15


open PauliPureTomo
open scoped ENNReal Classical


namespace Finite14
open Reindex15

set_option maxHeartbeats 900000 in
lemma finite_scheme :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ N : ℕ, 1 ≤ N →
      ∃ (U D : Type) (_ : Fintype U) (_ : Nonempty U) (_ : Fintype D) (_ : DecidableEq D)
        (q : U → D → Fin N) (f : U → (D → Bool) → ℝ),
        (Fintype.card D : ℝ) ≤ C * (1 / α ^ 2) * (1 + Real.log (1 / α)) ^ k ∧
        ∀ v : Fin N → ℝ, (∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) →
          (2/3:ℝ) ≤ ∑ u : U, (1 / (Fintype.card U : ℝ)) * ∑ o : D → Bool,
            (∏ i, radWeight (v (q u i)) (o i)) *
              (if |f u o - Real.sqrt ((∑ i, v i ^ 2) / N)| ≤ α then (1:ℝ) else 0) := by
  obtain ⟨C,k,hC,hnum⟩ := Num15.choose
  refine ⟨C,k,hC,?_⟩
  intro α ha ha' N hN
  obtain ⟨β,hb,hb',hscale,hcost⟩ := hnum α ha ha'
  let J := Fin (levelsJ β + 1)
  let T := fun j : J => tLevel β j.val
  let m := fun j : J => mLevel 1000000 β j.val
  let Ω (j : J) := Fin (T j) → Fin N × (Fin (m j) → Bool)
  let X : ∀ j : J, Ω j → ℝ := fun j s => rhatLevel 1000000 β j.val s
  let output (s : S J T m N) := Real.sqrt (∑ j, X j (s j))
  let q : U J T N → D J T m → Fin N := fun u i => u i.1 i.2.1
  let f : U J T N → (D J T m → Bool) → ℝ :=
    fun u o => output (fun j t => (u j t, fun a => o ⟨j,t,a⟩))
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  refine ⟨U J T N, D J T m, inferInstance, inferInstance, inferInstance, inferInstance, q, f, ?_, ?_⟩
  · have hsize : Fintype.card (D J T m) = ∑ j : J, T j * m j := by
      simp only [D, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    rw [hsize]
    exact hcost
  intro v hv
  let V := (∑ i, v i ^ 2) / (N : ℝ)
  let R := fun j : J => rTrue 1000000 β v j.val
  let w : ∀ j : J, Ω j → ℝ := fun _ s => levelWeight v s
  let L := 1 + Real.log (1/β)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hb).mpr hb'.le))
  have hw : ∀ j s, 0 ≤ w j s := by
    intro j s
    exact Finset.prod_nonneg fun t _ =>
      mul_nonneg (by positivity) (RadTail.prod_nonneg (hv (s t).1) (s t).2)
  have hm : ∀ j, ∑ s, w j s = 1 := fun j => Reindex15.mass (T := T j) (m := m j) hN v
  obtain ⟨hR, hV, hV'⟩ := Mass15.mass β hb hb' hN v hv
  have hsmall : 200 * (Fintype.card J : ℝ) * L * β ≤ α := by
    simpa only [J,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hscale
  have hh := Agg15.aggregate Ω w X hw hm R V β α L hR hV hV' hb hL ha' hsmall
  have hprob := hh (by
    intro j
    have hj := level15 1000000 le_rfl β hb hb' N hN v hv j.val (Nat.le_of_lt_succ j.isLt)
    simp only [rhatLevelProb,pow_one] at hj
    convert hj using 1)
  let Good := fun y : ℝ => |y - Real.sqrt V| ≤ α
  have hr := Reindex15.reindex J T m v (fun s => if Good (output s) then (1:ℝ) else 0)
  refine le_trans ?_ hr.symm.le
  convert hprob using 1

end Finite14

section

namespace Num14

-- The confidence parameter always contributes at least a fixed positive amount.
private lemma log_lower (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 / 2 ≤ Real.log (2 / δ) := by
  rw [Real.log_div (by norm_num) hδ.ne']
  linarith only [Real.log_two_gt_d9, Real.log_neg hδ hδ1]

-- Explicit repetition count, using the failure probability of each amplified block.
private lemma repetition (n : ℕ) (γ δ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ r : ℕ, (0.95 : ℝ) ^ r ≤ (γ / 2 ^ n) ^ 10 * δ ∧
      (r : ℝ) ≤ 1002 * ((n : ℝ) + Real.log (2 / γ) + 1) * Real.log (2 / δ) := by
  let B := (n : ℝ) + Real.log (2 / γ) + 1
  let D := Real.log (2 / δ)
  have hB : 1 ≤ B := by
    unfold B
    linarith only [Nat.cast_nonneg (α := ℝ) n, log_lower γ hγ hγ1]
  have hD : 1 / 2 ≤ D := log_lower δ hδ hδ1
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hDp : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hBD : D ≤ B * D := le_mul_of_one_le_left hDp.le hB
  have hBD' := mul_le_mul_of_nonneg_left hD hBp.le
  let r : ℕ := ⌈1000 * B * D⌉₊
  have hr : 1000 * B * D ≤ (r : ℝ) := Nat.le_ceil _
  refine ⟨r, ?_, ?_⟩
  · have hn : (n : ℝ) * Real.log 2 ≤ n :=
      mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
    have hγb : -B ≤ Real.log γ - (n : ℝ) * Real.log 2 := by
      unfold B
      rw [Real.log_div (by norm_num) hγ.ne']
      linarith only [hn, Real.log_two_gt_d9]
    have hδb : -D ≤ Real.log δ := by
      unfold D
      rw [Real.log_div (by norm_num) hδ.ne']
      linarith only [Real.log_two_gt_d9]
    have hdec := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : 0 < (0.95 : ℝ))) (Nat.cast_nonneg (α := ℝ) r)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_mul (by positivity) hδ.ne', Real.log_pow,
      Real.log_div hγ.ne' (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hdec, hγb, hδb, hBD, hBD', hr, hBp]
  · have hu : (r : ℝ) < 1000 * B * D + 1 := Nat.ceil_lt_add_one (by positivity)
    change (r : ℝ) ≤ 1002 * B * D
    linarith only [hu, hD, hBD]

lemma choose (C : ℝ) (k : ℕ) (hC : 0 < C) :
    ∃ (C' : ℝ) (k' : ℕ), 0 < C' ∧ ∀ (n : ℕ) (γ δ : ℝ), 0 < γ → γ < 1 → 0 < δ → δ < 1 →
      ∃ (α : ℝ) (r : ℕ), 0 < α ∧ α < 1 ∧ 2 * Real.sqrt (2 ^ n) * α = γ ∧
        (0.95:ℝ) ^ r ≤ (γ / 2 ^ n) ^ 10 * δ ∧
        (r:ℝ) * (C * (1 / α ^ 2) * (1 + Real.log (1 / α)) ^ k) ≤
          C' * 2 ^ n * ((n:ℝ) + Real.log (2 / γ) + 1) ^ k' * Real.log (2 / δ) / γ ^ 2 := by
  refine ⟨4008 * C, k + 1, by positivity, ?_⟩
  intro n γ δ hγ hγ1 hδ hδ1
  obtain ⟨r, hr, hr'⟩ := repetition n γ δ hγ hγ1 hδ hδ1
  let α := γ / (2 * Real.sqrt (2 ^ n))
  have hα : 0 < α := by unfold α; positivity
  have hα1 : α < 1 := by
    have hs : 1 ≤ Real.sqrt ((2 : ℝ) ^ n) := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
    unfold α
    rw [div_lt_one (by positivity)]
    linarith only [hγ1, hs]
  refine ⟨α, r, hα, hα1, mul_div_cancel₀ γ (by positivity), hr, ?_⟩
  have hlog : 1 + Real.log (1 / α) ≤ (n : ℝ) + Real.log (2 / γ) + 1 := by
    have he : 1 / α = 2 / γ * Real.sqrt (2 ^ n) := by unfold α; field_simp
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
      Real.log_pow]
    have hn : (n : ℝ) * Real.log 2 ≤ n :=
      mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
    linarith only [hn, Nat.cast_nonneg (α := ℝ) n]
  have hlogp : 0 < 1 + Real.log (1 / α) := by
    linarith only [Real.log_nonneg ((one_le_div hα).mpr hα1.le)]
  have hi : 1 / α ^ 2 = 4 * 2 ^ n / γ ^ 2 := by
    unfold α
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hBp := lt_of_lt_of_le hlogp hlog
  have hDp : 0 < Real.log (2 / δ) := by linarith only [log_lower δ hδ hδ1]
  calc
    _ ≤ (1002 * ((n : ℝ) + Real.log (2 / γ) + 1) * Real.log (2 / δ)) *
        (C * (1 / α ^ 2) * ((n : ℝ) + Real.log (2 / γ) + 1) ^ k) := by
      exact mul_le_mul hr' (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlogp.le hlog k) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [hi, pow_succ]; ring

end Num14

end

section

namespace Amp14

noncomputable def median {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  sInf {u : ℝ | r < 2 * (Finset.univ.filter fun j => x j ≤ u).card}

lemma overlap {r : ℕ} (S T : Finset (Fin r))
    (hS : r < 2 * S.card) (hT : r < 2 * T.card) : (S ∩ T).Nonempty := by
  have h := Finset.card_le_univ (S ∪ T)
  rw [Fintype.card_fin] at h
  rw [← Finset.card_pos, Finset.card_inter]
  omega

lemma median_close {r : ℕ} (x : Fin r → ℝ) (V α : ℝ)
    (h : r < 2 * (Finset.univ.filter fun j => |x j - V| ≤ α).card) :
    |median x - V| ≤ α := by
  let U : Set ℝ := {u | r < 2 * (Finset.univ.filter fun j => x j ≤ u).card}
  have hu : V + α ∈ U := by
    have hs : (Finset.univ.filter fun j => |x j - V| ≤ α) ⊆
        (Finset.univ.filter fun j => x j ≤ V + α) := by
      apply Finset.monotone_filter_right
      intro j _ hj
      linarith only [(abs_le.mp hj).2]
    exact h.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card hs))
  have hl : ∀ u ∈ U, V - α ≤ u := by
    intro u hmem
    obtain ⟨j, hj⟩ := overlap (Finset.univ.filter fun j => |x j - V| ≤ α)
      (Finset.univ.filter fun j => x j ≤ u) h hmem
    obtain ⟨hg, hb⟩ := Finset.mem_inter.mp hj
    linarith only [(abs_le.mp (Finset.mem_filter.mp hg).2).1, (Finset.mem_filter.mp hb).2]
  change |sInf U - V| ≤ α
  exact abs_le.mpr ⟨by linarith only [le_csInf ⟨_, hu⟩ hl],
    by linarith only [csInf_le ⟨_, hl⟩ hu]⟩

lemma penalty_large {r : ℕ} (P : Fin r → Prop) [DecidablePred P]
    (h : ¬ r < 2 * (Finset.univ.filter P).card) :
    1 ≤ ∏ j, (if P j then (3 / 4 : ℝ) else 4 / 3) := by
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hle : (Finset.univ.filter P).card ≤ (Finset.univ.filter fun j => ¬ P j).card := by
    omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  calc
    1 = (3 / 4 : ℝ) ^ (Finset.univ.filter P).card * (4 / 3 : ℝ) ^ (Finset.univ.filter P).card := by
      rw [← mul_pow, show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle) (by positivity)

lemma amplify (r : ℕ) : ∃ med : (Fin r → ℝ) → ℝ,
    ∀ (Ω : Type) [Fintype Ω] (w X : Ω → ℝ) (V α : ℝ),
      (∀ s, 0 ≤ w s) → (∑ s, w s) = 1 →
      (2 / 3 : ℝ) ≤ (∑ s, w s * (if |X s - V| ≤ α then (1 : ℝ) else 0)) →
      1 - (0.95 : ℝ) ^ r ≤ ∑ s : Fin r → Ω, (∏ j, w (s j)) *
        (if |med (fun j => X (s j)) - V| ≤ α then (1 : ℝ) else 0) := by
  refine ⟨median, ?_⟩
  intro Ω _ w X V α hw hm hp
  let f := fun s => w s * (if |X s - V| ≤ α then (3 / 4 : ℝ) else 4 / 3)
  have hf (s : Ω) : 0 ≤ f s := by
    apply mul_nonneg (hw s)
    split <;> norm_num
  have hmean : (∑ s, f s) ≤ 0.95 := by
    calc
      _ = (∑ s, w s) * (4 / 3) -
          (∑ s, w s * (if |X s - V| ≤ α then (1 : ℝ) else 0)) * (7 / 12) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [f]
        split <;> ring
      _ ≤ _ := by rw [hm]; linarith only [hp]
  have hpoint (s : Fin r → Ω) :
      (∏ j, w (s j)) ≤ (∏ j, w (s j)) *
        (if |median (fun j => X (s j)) - V| ≤ α then (1 : ℝ) else 0) + ∏ j, f (s j) := by
    split
    · rw [mul_one]
      exact le_add_of_nonneg_right (Finset.prod_nonneg fun j _ => hf (s j))
    · rename_i hbad
      have hcount := mt (median_close (fun j => X (s j)) V α) hbad
      dsimp only [f]
      rw [mul_zero, zero_add, Finset.prod_mul_distrib]
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => hw (s j))
        (penalty_large (fun j => |X (s j) - V| ≤ α) hcount)
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpoint s)
  rw [Finset.sum_add_distrib, ← Fintype.sum_pow w r, ← Fintype.sum_pow f r, hm, one_pow] at htotal
  apply sub_le_iff_le_add.mpr
  exact htotal.trans (add_le_add_right
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun s _ => hf s)) hmean r) _)

end Amp14

end

-- Only import the six operators and types used below. The testing library also defines IsDensity.
open LindbladTolerant.Testing (Op Qubits hsNorm onePauli Pauli pauliMatrix)
section
set_option autoImplicit false

namespace Bound14
open scoped Matrix ComplexOrder

private lemma letter_star (p : Fin 4) (x y : Bool) :
    star (onePauli p y x) = onePauli p x y := by
  fin_cases p <;> cases x <;> cases y <;> norm_num [onePauli, Fin.ext_iff, Complex.star_def]

private lemma letter_sq (p : Fin 4) (x y : Bool) :
    (∑ z : Bool, onePauli p x z * onePauli p z y) = if x = y then 1 else 0 := by
  fin_cases p <;> cases x <;> cases y <;> norm_num [onePauli, Fin.ext_iff, Fintype.sum_bool, Complex.I_mul_I]

lemma pauli_star {n : ℕ} (P : Pauli n) : (pauliMatrix P)ᴴ = pauliMatrix P := by
  ext x y : 1
  rw [Matrix.conjTranspose_apply]
  unfold pauliMatrix
  rw [Complex.star_def, map_prod]
  exact Finset.prod_congr rfl fun i _ => letter_star (P i) (x i) (y i)

lemma pauli_sq {n : ℕ} (P : Pauli n) : pauliMatrix P * pauliMatrix P = 1 := by
  ext x y : 1
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold pauliMatrix
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i z => onePauli (P i) (x i) z * onePauli (P i) z (y i))]
  simp only [letter_sq, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.mem_univ, forall_const, ← funext_iff]

private lemma upper {n : ℕ} (ρ : Op (Qubits n)) (hρ : IsDensity ρ)
    (A : Op (Qubits n)) (hA : Aᴴ = A) (hs : A * A = 1) :
    (A * ρ).trace.re ≤ 1 := by
  have hp := (hρ.1.mul_mul_conjTranspose_same (1 - A)).trace_nonneg
  rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA,
    sub_mul, one_mul, mul_sub, mul_one, hs, sub_mul, sub_mul, sub_mul, one_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hρ.2] at hp
  have h := (Complex.nonneg_iff.mp hp).1
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith only [h]

lemma bound {n : ℕ} (ρ : Op (Qubits n)) (hρ : IsDensity ρ) (P : Pauli n) :
    |(pauliMatrix P * ρ).trace.re| ≤ 1 := by
  refine abs_le.mpr ⟨?_, upper ρ hρ _ (pauli_star P) (pauli_sq P)⟩
  have h := upper ρ hρ (-pauliMatrix P) (by rw [Matrix.conjTranspose_neg, pauli_star])
    (by rw [neg_mul_neg, pauli_sq])
  rw [neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  linarith only [h]

end Bound14

end

section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate ComplexOrder Matrix
namespace Parse14

private lemma one_star (p : Fin 4) (i j : Bool) :
    conj (onePauli p j i) = onePauli p i j := by
  fin_cases p <;> cases i <;> cases j <;> norm_num [onePauli, Fin.ext_iff]

private lemma real_trace {n : ℕ} (P : Pauli n) (M : Op (Qubits n)) (hM : M.IsHermitian) :
    ((pauliMatrix P * M).trace.re : ℂ) = (pauliMatrix P * M).trace := by
  have hp : (pauliMatrix P)ᴴ = pauliMatrix P := by
    ext i j : 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, pauliMatrix, map_prod, one_star]
  rw [← Complex.conj_eq_iff_re]
  change star (pauliMatrix P * M).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hp, hM.eq, Matrix.trace_mul_comm]

-- Matrix elements of the swap operator as a sum over one-qubit Paulis.
private lemma one_swap (a b i j : Bool) :
    (∑ p : Fin 4, onePauli p a b * onePauli p i j) = if a = j ∧ b = i then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [onePauli, Fin.ext_iff]

private lemma swap_sum {n : ℕ} (a b i j : Qubits n) :
    (∑ P : Pauli n, pauliMatrix P a b * pauliMatrix P i j) =
      if a = j ∧ b = i then (2 : ℂ) ^ n else 0 := by
  simp only [pauliMatrix, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Fin 4) (fun q p =>
    onePauli p (a q) (b q) * onePauli p (i q) (j q))]
  simp only [one_swap, Finset.prod_ite_zero, Finset.mem_univ, forall_const, forall_and,
    ← funext_iff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

-- Summing the coefficients times their Pauli matrices reconstructs 2^n M.
private lemma reconstruct {n : ℕ} (M : Op (Qubits n)) :
    (∑ P : Pauli n, (pauliMatrix P * M).trace • pauliMatrix P) = (2 : ℂ) ^ n • M := by
  ext i j : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a, ∑ b, (∑ P : Pauli n, pauliMatrix P a b * pauliMatrix P i j) * M b a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun P _ => mul_right_comm _ _ _
    _ = _ := by
      simp only [swap_sum, ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma trace_sq {n : ℕ} (M : Op (Qubits n)) (hM : M.IsHermitian) :
    (M * M).trace = ((∑ i, ∑ j, Complex.normSq (M i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.mul_conj, ← Complex.star_def, hM.apply]

private lemma real_sum {n : ℕ} (M : Op (Qubits n)) (hM : M.IsHermitian) :
    (∑ P : Pauli n, (pauliMatrix P * M).trace.re ^ 2) =
      (2 : ℝ) ^ n * ∑ i, ∑ j, Complex.normSq (M i j) := by
  have ht := congrArg (fun A : Op (Qubits n) => (A * M).trace) (reconstruct M)
  simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, trace_sq M hM] at ht
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
    real_trace _ M hM, sq]
  simpa only [Complex.ofReal_sum] using ht

lemma parseval {n : ℕ} (ρ σ : Op (Qubits n)) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    hsNorm (ρ - σ) = 2 * Real.sqrt (2 ^ n) *
      Real.sqrt ((∑ P : Pauli n, (((pauliMatrix P * ρ).trace.re -
        (pauliMatrix P * σ).trace.re) / 2) ^ 2) / (Fintype.card (Pauli n) : ℝ)) := by
  have hd := real_sum (ρ - σ) (hρ.1.isHermitian.sub hσ.1.isHermitian)
  simp only [mul_sub, Matrix.trace_sub, Complex.sub_re] at hd
  have hc : (Fintype.card (Pauli n) : ℝ) = ((2 : ℝ) ^ n) ^ 2 := by
    simp only [Pauli, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  unfold hsNorm
  have hm : 0 ≤ ∑ i, ∑ j, Complex.normSq ((ρ - σ) i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [Real.sqrt_eq_iff_eq_sq hm (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hc]
  simp only [div_pow, ← Finset.sum_div, hd]
  field_simp
end Parse14

end

section

namespace Sim14

lemma mix {n : ℕ} (D : Type) [Fintype D] [DecidableEq D] (q : D → Pauli n)
    (ρ σ : Op (Qubits n)) (f : (D → Bool) → ℝ) :
    (∑ b : D → Bool, (1 / (Fintype.card (D → Bool) : ℝ)) *
      ∑ o : D → Bool, (∏ i, obsWeight (if b i then σ else ρ) (q i) (o i)) *
        f (fun i => xor (b i) (o i))) =
    ∑ y : D → Bool, (∏ i, radWeight (((pauliMatrix (q i) * ρ).trace.re -
      (pauliMatrix (q i) * σ).trace.re) / 2) (y i)) * f y := by
  let w (y : D → Bool) (i : D) (b : Bool) :=
    (1 / 2 : ℝ) * obsWeight (if b then σ else ρ) (q i) (xor b (y i))
  calc
    _ = ∑ b : D → Bool, ∑ y : D → Bool, (∏ i, w y i (b i)) * f y := by
      refine Finset.sum_congr rfl fun b _ => ?_
      let flip (y : D → Bool) := fun i => xor (b i) (y i)
      have inv : Function.Involutive flip := by
        intro y
        funext i
        unfold flip
        cases b i <;> cases y i <;> rfl
      let e : (D → Bool) ≃ (D → Bool) := ⟨flip, flip, inv, inv⟩
      rw [← e.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      change 1 / (Fintype.card (D → Bool) : ℝ) *
        ((∏ i, obsWeight (if b i then σ else ρ) (q i) (flip y i)) * f (flip (flip y))) = _
      rw [inv y, ← mul_assoc]
      simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
        div_pow, one_pow, flip]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, ← Fintype.prod_sum (κ := fun _ => Bool) (w y)]
      refine congrArg (· * f y) (Finset.prod_congr rfl fun i _ => ?_)
      rw [Fintype.sum_bool]
      unfold w
      cases y i <;> simp [obsWeight, radWeight, sgn] <;> ring

end Sim14

end

section

open scoped ENNReal Classical

namespace Encode14

private lemma ofReal_sum_le {U : Type} (s : Finset U) (g : U → ℝ) :
    ENNReal.ofReal (∑ u ∈ s, g u) ≤ ∑ u ∈ s, ENNReal.ofReal (g u) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)

private lemma map_lower {U Z : Type} [Fintype U] [Nonempty U] (e : U → Z)
    (g : Z → ℝ) (p : ℝ)
    (h : p ≤ ∑ u, (1 / (Fintype.card U : ℝ)) * g (e u)) :
    ENNReal.ofReal p ≤ ∑' z, (PMF.map e (PMF.uniformOfFintype U)) z * ENNReal.ofReal (g z) := by
  have hsum : (∑' z, (PMF.map e (PMF.uniformOfFintype U)) z * ENNReal.ofReal (g z)) =
      ∑ u, (Fintype.card U : ℝ≥0∞)⁻¹ * ENNReal.ofReal (g (e u)) := by
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_right, ite_mul, zero_mul]
    rw [ENNReal.tsum_comm, tsum_fintype]
    simp only [tsum_ite_eq, PMF.uniformOfFintype_apply]
  have hc : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hsum]
  refine (ENNReal.ofReal_le_ofReal h).trans ((ofReal_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro u _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hc,
    ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]

private lemma list_eq {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] (e : D ≃ Fin (Fintype.card D))
    (q : D → Bool × Pauli n) (f : (D → Bool) → ℝ) (ρ σ : Op (Qubits n)) (Good : ℝ → Prop) :
    let l := List.ofFn (q ∘ e.symm)
    (∑ o : Fin l.length → Bool, (∏ i, obsWeight (if (l.get i).1 then σ else ρ) (l.get i).2 (o i)) *
      (if Good (f (fun i => (List.ofFn o).getD (e i).val false)) then (1 : ℝ) else 0)) =
    ∑ o : D → Bool, (∏ i, obsWeight (if (q i).1 then σ else ρ) (q i).2 (o i)) *
      (if Good (f o) then (1 : ℝ) else 0) := by
  intro l
  let e' : D ≃ Fin l.length := e.trans (finCongr (by simp [l]))
  have hget (i : D) : l.get (e' i) = q i := by
    simp [l, e']
  refine Fintype.sum_equiv (e'.symm.arrowCongr (Equiv.refl Bool)) _ _ ?_
  intro o
  have ho : (fun i => (List.ofFn o).getD (e i).val false) = o ∘ e' := by
    funext i
    have hi : (e i).val < l.length := (e' i).isLt
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),
      List.getElem_ofFn]
    rfl
  have he : (e'.symm.arrowCongr (Equiv.refl Bool)) o = o ∘ e' := by
    funext i
    simp [Equiv.arrowCongr_apply]
  rw [he, ho]
  congr 1
  symm
  refine Fintype.prod_equiv e' _ _ ?_
  intro i
  rw [hget]
  rfl

lemma encode {n : ℕ} (U D : Type) [Fintype U] [Nonempty U] [Fintype D] [DecidableEq D]
    (q : U → D → Bool × Pauli n) (f : U → (D → Bool) → ℝ) :
    ∃ (law : PMF (List (Bool × Pauli n) × ℕ)) (est : List (Bool × Pauli n) → ℕ → List Bool → ℝ),
      (∀ z ∈ law.support, z.1.length = Fintype.card D) ∧
      ∀ (ρ σ : Op (Qubits n)) (Good : ℝ → Prop) (p : ℝ),
      p ≤ ∑ u : U, (1 / (Fintype.card U : ℝ)) * ∑ o : D → Bool,
        (∏ i, obsWeight (if (q u i).1 then σ else ρ) (q u i).2 (o i)) * (if Good (f u o) then (1:ℝ) else 0) →
      ENNReal.ofReal p ≤ pauliPairSuccess law est ρ σ Good := by
  let e := Fintype.equivFin D
  let idx : U → ℕ := Fin.val ∘ Fintype.equivFin U
  have hi : Function.Injective idx := Fin.val_injective.comp (Fintype.equivFin U).injective
  let ask (u : U) := (List.ofFn (q u ∘ e.symm), idx u)
  let est (_ : List (Bool × Pauli n)) (n : ℕ) (l : List Bool) :=
    f (Function.invFun idx n) (fun i => l.getD (e i).val false)
  refine ⟨PMF.map ask (PMF.uniformOfFintype U), est, ?_, ?_⟩
  · intro z hz
    rw [PMF.support_map] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact List.length_ofFn
  intro ρ σ Good p h
  unfold pauliPairSuccess
  refine map_lower ask _ p ?_
  refine h.trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro u _
  congr 1
  simp only [ask, est, Function.leftInverse_invFun hi u]
  exact (list_eq e (q u) (f u) ρ σ Good).symm

end Encode14

end

section
open scoped ENNReal Classical
noncomputable section
namespace Repeat14

variable {U D : Type} [Fintype U] [Nonempty U] [Fintype D] [DecidableEq D] {N : ℕ}

def wt (q : U → D → Fin N) (v : Fin N → ℝ) (s : U × (D → Bool)) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∏ i, radWeight (v (q s.1 i)) (s.2 i)

omit [DecidableEq D] in
lemma wt_pos (q : U → D → Fin N) (v : Fin N → ℝ) (hv : ∀ i, v i ∈ Set.Icc (-1:ℝ) 1)
    (s : U × (D → Bool)) : 0 ≤ wt q v s := by
  apply mul_nonneg (by positivity)
  apply Finset.prod_nonneg
  intro i _
  obtain ⟨h,h'⟩ := hv (q s.1 i)
  cases hbit : s.2 i <;> norm_num [radWeight,sgn] <;> linarith

lemma wt_mass (q : U → D → Fin N) (v : Fin N → ℝ) : ∑ s, wt q v s = 1 := by
  have hsum (u : U) : (∑ o : D → Bool, ∏ i, radWeight (v (q u i)) (o i)) = 1 := by
    have h1 (x : ℝ) : ∑ b, radWeight x b = 1 := by
      norm_num [Fintype.sum_bool,radWeight,sgn]
      ring
    rw [← Fintype.prod_sum (κ := fun _ : D => Bool) (fun i => radWeight (v (q u i)))]
    simp only [h1,Finset.prod_const_one]
  rw [Fintype.sum_prod_type]
  simp only [wt,← Finset.mul_sum,hsum,mul_one,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hu : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

def blocks (r : ℕ) (U D : Type) :
    ((Fin r → U) × (Fin r × D → Bool)) ≃ (Fin r → U × (D → Bool)) where
  toFun x j := (x.1 j, fun d => x.2 (j,d))
  invFun x := (fun j => (x j).1,fun i => (x i.1).2 i.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty U] in
lemma product (r : ℕ) (q : U → D → Fin N) (v : Fin N → ℝ)
    (F : (Fin r → U × (D → Bool)) → ℝ) :
    (∑ s : Fin r → U × (D → Bool), (∏ j, wt q v (s j)) * F s) =
      ∑ u : Fin r → U, (1 / (Fintype.card (Fin r → U) : ℝ)) *
        ∑ o : Fin r × D → Bool,
          (∏ i, radWeight (v (q (u i.1) i.2)) (o i)) * F (blocks r U D (u,o)) := by
  rw [← Equiv.sum_comp (blocks r U D) (fun s => (∏ j, wt q v (s j)) * F s), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← mul_assoc]
  congr 1
  simp only [wt,blocks,Equiv.coe_fn_mk, Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fun,Fintype.card_fin, Nat.cast_pow, div_pow, one_pow]
  rw [Fintype.prod_prod_type]

omit [Nonempty U] in
lemma mix_all {n : ℕ} (q : U → D → Pauli n) (ρ σ : Op (Qubits n))
    (F : U → (D → Bool) → ℝ) :
    (∑ s : U × (D → Bool), (1 / (Fintype.card (U × (D → Bool)) : ℝ)) *
      ∑ o : D → Bool, (∏ i, obsWeight (if s.2 i then σ else ρ) (q s.1 i) (o i)) *
        F s.1 (fun i => xor (s.2 i) (o i))) =
    ∑ u : U, (1 / (Fintype.card U : ℝ)) *
      ∑ o : D → Bool, (∏ i, radWeight (((pauliMatrix (q u i) * ρ).trace.re -
        (pauliMatrix (q u i) * σ).trace.re)/2) (o i)) * F u o := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Sim14.mix D (q u) ρ σ (F u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, Fintype.card_prod, Nat.cast_mul,one_div,one_div,one_div,mul_inv]
end Repeat14

end

open Repeat14
open scoped ENNReal Classical


-- The finite randomized experiment is fixed before the two states are supplied.
set_option maxHeartbeats 1300000 in
theorem solution :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (n : ℕ) (γ δ : ℝ), 0 < γ → γ < 1 → 0 < δ → δ < 1 →
      ∃ (law : PMF (List (Bool × Pauli n) × ℕ))
        (est : List (Bool × Pauli n) → ℕ → List Bool → ℝ),
        (∀ q ∈ law.support, (q.1.length : ℝ) ≤
          C * 2 ^ n * ((n : ℝ) + Real.log (2 / γ) + 1) ^ k * Real.log (2 / δ) / γ ^ 2) ∧
        ∀ ρ σ : Op (Qubits n), IsDensity ρ → IsDensity σ →
          ENNReal.ofReal (1 - (γ / 2 ^ n) ^ 10 * δ) ≤
            pauliPairSuccess law est ρ σ (fun D => |D - hsNorm (ρ - σ)| ≤ γ) := by
  obtain ⟨C,k,hC,hbase⟩ := Finite14.finite_scheme
  obtain ⟨C',k',hC',hnum⟩ := Num14.choose C k hC
  refine ⟨C',k',hC',?_⟩
  intro n γ δ hγ hγ' hδ hδ'
  obtain ⟨α,r,ha,ha',hscale,hprob,hcost⟩ := hnum n γ δ hγ hγ' hδ hδ'
  let N := Fintype.card (Pauli n)
  let e : Fin N ≃ Pauli n := (Fintype.equivFin _).symm
  obtain ⟨U,D,iU,neU,iD,deD,q,f,hsize,hbase'⟩ := hbase α ha ha' N Fintype.card_pos
  obtain ⟨med,hmed⟩ := Amp14.amplify r
  let c := 2 * Real.sqrt ((2:ℝ)^n)
  let B := Fin r × D
  let A := (Fin r → U) × (B → Bool)
  let p : (Fin r → U) → B → Pauli n := fun u i => e (q (u i.1) i.2)
  let ask : A → B → Bool × Pauli n := fun s i => (s.2 i,p s.1 i)
  let X := fun s : U × (D → Bool) => c * f s.1 s.2
  let readout (u : Fin r → U) (o : B → Bool) :=
    med (fun j => X (blocks r U D (u,o) j))
  let estimator : A → (B → Bool) → ℝ :=
    fun s o => readout s.1 (fun i => xor (s.2 i) (o i))
  obtain ⟨law,est,hq,hs⟩ := Encode14.encode A B ask estimator
  refine ⟨law,est,?_,?_⟩
  · intro z hz
    rw [hq z hz, show Fintype.card B = r * Fintype.card D by
      simp only [B,Fintype.card_prod,Fintype.card_fin], Nat.cast_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg r)) hcost
  intro ρ σ hρ hσ
  let v := fun i : Fin N => ((pauliMatrix (e i) * ρ).trace.re -
    (pauliMatrix (e i) * σ).trace.re) / 2
  have hv : ∀ i, v i ∈ Set.Icc (-1:ℝ) 1 := by
    intro i
    obtain ⟨h1,h2⟩ := abs_le.mp (Bound14.bound ρ hρ (e i))
    obtain ⟨h3,h4⟩ := abs_le.mp (Bound14.bound σ hσ (e i))
    unfold v
    constructor <;> linarith
  let R := Real.sqrt ((∑ i, v i ^ 2) / (N:ℝ))
  have heq : hsNorm (ρ - σ) = c * R := by
    rw [Parse14.parseval ρ σ hρ hσ, ← e.sum_comp (fun P =>
      (((pauliMatrix P * ρ).trace.re - (pauliMatrix P * σ).trace.re) / 2) ^ 2)]
  have hone : (2/3:ℝ) ≤ ∑ s : U × (D → Bool), wt q v s *
      (if |X s - hsNorm (ρ - σ)| ≤ γ then (1:ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    refine (hbase' v hv).trans_eq (Finset.sum_congr rfl ?_)
    intro u _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← mul_assoc]
    congr 1
    have hc : 0 < c := by unfold c; positivity
    have hiff : |X (u,o) - hsNorm (ρ - σ)| ≤ γ ↔ |f u o - R| ≤ α := by
      change |c * f u o - hsNorm (ρ - σ)| ≤ γ ↔ _
      rw [heq, ← mul_sub, abs_mul, abs_of_pos hc, ← hscale]
      exact mul_le_mul_iff_right₀ hc
    rw [if_congr hiff rfl rfl]
  have hamp := hmed _ (wt q v) X (hsNorm (ρ - σ)) γ (wt_pos q v hv) (wt_mass q v) hone
  let G := fun z => |z - hsNorm (ρ - σ)| ≤ γ
  apply hs ρ σ G
  have hmix := Repeat14.mix_all p ρ σ (fun u y => if G (readout u y) then (1:ℝ) else 0)
  have hprod := Repeat14.product r q v
    (fun s => if G (med (fun j => X (s j))) then (1:ℝ) else 0)
  have hfinal := (sub_le_sub_left hprob 1).trans hamp
  refine le_trans ?_ hmix.symm.le
  refine le_trans ?_ hprod.le
  convert hfinal using 1
