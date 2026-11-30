-- Prove2me | solution 1 for MaoLowDegree.Counterexample.tl_planted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:46:34.503741+00:00
-- url     : https://prove2.me/submissions/8bf76bcc-262b-4885-a9bf-2a8dbd3c82f0

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

namespace PLTNoise
open MaoLowDegree.Counterexample

variable {n : ℕ}

def pE (ε : Rate) : ℝ≥0∞ := ENNReal.ofNNReal ⟨ε.val, ε.property.1⟩

def kk (ε : Rate) (a b : Bool) : ℝ≥0∞ := (if a = b then 1 - pE ε else 0) + pE ε * 2⁻¹

lemma resampleEdge_apply (ε : Rate) (e : Edge n) (P : GraphLaw n) (x : Graph n) :
    resampleEdge ε e P x =
      ∑ z, P z * ((if ∀ f, f ≠ e → z f = x f then 1 else 0) * kk ε (z e) (x e)) := by
  unfold resampleEdge
  rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.bernoulli_apply,
    PMF.uniformOfFintype_apply, Fintype.card_bool, cond_true, cond_false, if_true, if_false]
  erw [PMF.bernoulli_apply, PMF.bernoulli_apply]
  simp only [cond_true, cond_false, ENNReal.coe_sub, ENNReal.coe_one, Bool.false_eq_true, if_false]
  change pE ε * _ + (1 - pE ε) * _ = _
  have h2 : ((2 : ℕ) : ℝ≥0∞)⁻¹ + ((2 : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
    simpa using ENNReal.inv_two_add_inv_two
  by_cases hag : ∀ f, f ≠ e → z f = x f
  · have hx : x = Function.update z e (x e) := by
      funext f
      by_cases hf : f = e
      · subst hf; simp
      · rw [Function.update_of_ne hf]; exact (hag f hf).symm
    rw [if_pos hag, one_mul]
    cases hxe : x e
    · have h1 : x ≠ Function.update z e true := by
        intro h; have := congrFun h e; simp [hxe] at this
      have h0 : x = Function.update z e false := by rw [hx, hxe]
      by_cases hze : z e = false
      · have hxz : x = z := by rw [h0, ← hze, Function.update_eq_self]
        simp only [if_neg h1, if_pos h0, if_pos hxz, hze, if_true]
        rw [h2]; simp only [kk, Nat.cast_ofNat, zero_add, add_zero, mul_one, if_true]; ring
      · have hxz : x ≠ z := by intro h; rw [h] at hxe; exact hze hxe
        simp only [if_neg h1, if_pos h0, if_neg hxz]
        simp [kk, hze]
    · have h1 : x ≠ Function.update z e false := by
        intro h; have := congrFun h e; simp [hxe] at this
      have h0 : x = Function.update z e true := by rw [hx, hxe]
      by_cases hze : z e = true
      · have hxz : x = z := by rw [h0, ← hze, Function.update_eq_self]
        simp only [if_neg h1, if_pos h0, if_pos hxz, hze, if_true]
        rw [h2]; simp only [kk, Nat.cast_ofNat, zero_add, add_zero, mul_one, if_true]; ring
      · have hxz : x ≠ z := by intro h; rw [h] at hxe; exact hze hxe
        simp only [if_neg h1, if_pos h0, if_neg hxz]
        simp [kk, hze]
  · rw [if_neg hag, zero_mul]
    have hne : ∀ b, x ≠ Function.update z e b := by
      intro b h; apply hag; intro f hf; rw [h, Function.update_of_ne hf]
    have hxz : x ≠ z := by intro h; apply hag; intro f _; rw [h]
    simp [hne, hxz]

lemma foldl_apply (ε : Rate) (L : List (Edge n)) (hL : L.Nodup) (P : GraphLaw n) (y : Graph n) :
    (L.foldl (fun Q e => resampleEdge ε e Q) P) y =
      ∑ x, P x * ((∏ e ∈ L.toFinset, kk ε (x e) (y e)) *
        (if ∀ e, e ∉ L → x e = y e then 1 else 0)) := by
  induction L generalizing P with
  | nil =>
    simp only [List.foldl_nil, List.toFinset_nil, Finset.prod_empty, one_mul, List.not_mem_nil,
      not_false_eq_true, forall_const]
    have : ∀ x : Graph n, (if ∀ e, x e = y e then (1 : ℝ≥0∞) else 0) = if y = x then 1 else 0 := by
      intro x
      by_cases h : y = x
      · subst h; simp
      · rw [if_neg h, if_neg]; intro h'; exact h (funext fun e => (h' e).symm)
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | cons e L ih =>
    rw [List.nodup_cons] at hL
    rw [List.foldl_cons, ih hL.2]
    simp only [resampleEdge_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (Function.update z e (y e))]
    · have hA : ∀ f, f ≠ e → z f = Function.update z e (y e) f := by
        intro f hf; rw [Function.update_of_ne hf]
      rw [if_pos hA, one_mul, Function.update_self]
      rw [List.toFinset_cons, Finset.prod_insert (by simpa using hL.1)]
      have hP : ∏ x ∈ L.toFinset, kk ε (Function.update z e (y e) x) (y x) =
          ∏ x ∈ L.toFinset, kk ε (z x) (y x) := by
        refine Finset.prod_congr rfl fun f hf => ?_
        have : f ≠ e := by rintro rfl; exact hL.1 (by simpa using hf)
        rw [Function.update_of_ne this]
      rw [hP]
      have hI : (∀ f, f ∉ L → Function.update z e (y e) f = y f) ↔ (∀ f, f ∉ e :: L → z f = y f) := by
        constructor
        · intro h f hf
          rw [List.mem_cons, not_or] at hf
          have := h f hf.2; rwa [Function.update_of_ne hf.1] at this
        · intro h f hf
          by_cases hfe : f = e
          · subst hfe; simp
          · rw [Function.update_of_ne hfe]; apply h; rw [List.mem_cons, not_or]; exact ⟨hfe, hf⟩
      simp only [hI]; ring
    · intro x _ hx
      by_cases hA : ∀ f, f ≠ e → z f = x f
      · have hxe : x e ≠ y e := by
          intro h; apply hx; funext f
          by_cases hfe : f = e
          · subst hfe; simp [h]
          · rw [Function.update_of_ne hfe]; exact (hA f hfe).symm
        have : ¬ ∀ f, f ∉ L → x f = y f := fun h => hxe (h e hL.1)
        rw [if_pos hA, if_neg this]; simp
      · rw [if_neg hA]; simp
    · intro h; exact absurd (Finset.mem_univ _) h

lemma noise_apply (ε : Rate) (P : GraphLaw n) (y : Graph n) :
    noise ε P y = ∑ x, P x * ∏ e, kk ε (x e) (y e) := by
  unfold noise
  rw [foldl_apply ε _ (Finset.nodup_toList _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (Finset.univ : Finset (Edge n)).toList.toFinset = Finset.univ := by
    ext e; simp
  rw [h1, if_pos (fun e he => absurd (Finset.mem_toList.2 (Finset.mem_univ e)) he), mul_one]

def wR (ε : Rate) (R : Finset (Edge n)) : ℝ :=
  ε.val ^ R.card * (1 - ε.val) ^ (Fintype.card (Edge n) - R.card)

lemma ofReal_eps (ε : Rate) : ENNReal.ofReal ε.val = pE ε := by
  unfold pE; rw [ENNReal.ofReal, Real.toNNReal_of_nonneg ε.property.1]; rfl

lemma ofReal_one_sub_eps (ε : Rate) : ENNReal.ofReal (1 - ε.val) = 1 - pE ε := by
  rw [ENNReal.ofReal_sub _ ε.property.1, ENNReal.ofReal_one, ofReal_eps]

lemma sum_prod_compl (ε : Rate) (x : Graph n) (R : Finset (Edge n)) :
    ∑ y : Graph n, ∏ e ∈ Rᶜ, (if x e = y e then 1 - pE ε else 0) =
      2 ^ R.card * (1 - pE ε) ^ (Fintype.card (Edge n) - R.card) := by
  set H : Edge n → Bool → ℝ≥0∞ := fun e b => if e ∈ R then (1 : ℝ≥0∞) else if x e = b then 1 - pE ε else 0
    with hH
  have h1 : ∀ y : Graph n, ∏ e ∈ Rᶜ, (if x e = y e then 1 - pE ε else 0) =
      ∏ e, H e (y e) := by
    intro y
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => e ∈ R)]
    have hA : ∏ e ∈ Finset.univ.filter (fun e => e ∈ R), H e (y e) = 1 :=
      Finset.prod_eq_one fun e he => by simp [hH, (Finset.mem_filter.1 he).2]
    rw [hA, one_mul]
    have hB : Finset.univ.filter (fun e => e ∉ R) = Rᶜ := by ext e; simp
    rw [hB]
    refine Finset.prod_congr rfl fun e he => ?_
    simp [hH, Finset.mem_compl.1 he]
  simp only [h1]
  rw [← Fintype.prod_sum]
  have h2 : ∀ e, ∑ b : Bool, H e b = if e ∈ R then 2 else 1 - pE ε := by
    intro e
    simp only [hH]
    by_cases he : e ∈ R
    · simp only [he, if_true, Fintype.sum_bool]; norm_num
    · simp only [he, if_false, Fintype.sum_bool]
      cases x e <;> simp
  simp only [h2]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · congr 1; ext e; simp
  · rw [← Finset.card_compl]; congr 1; ext e; simp

lemma noise_lower (ε : Rate) (P : GraphLaw n) (E : Graph n → Prop)
    (good : Finset (Edge n) → Prop)
    (h : ∀ x, P x ≠ 0 → ∀ R, good R → ∀ y : Graph n, (∀ e, e ∉ R → y e = x e) → E y) :
    ENNReal.ofReal (∑ R ∈ Finset.univ.filter good, wR ε R) ≤ probE (noise ε P) E := by
  set N := Fintype.card (Edge n)
  have hG : ENNReal.ofReal (∑ R ∈ Finset.univ.filter good, wR ε R) =
      ∑ R ∈ Finset.univ.filter good, pE ε ^ R.card * (1 - pE ε) ^ (N - R.card) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun R _ => ?_
      unfold wR
      rw [ENNReal.ofReal_mul (pow_nonneg ε.property.1 _), ENNReal.ofReal_pow ε.property.1,
        ENNReal.ofReal_pow (by linarith [ε.property.2]), ofReal_eps, ofReal_one_sub_eps]
    · intro R _
      exact mul_nonneg (pow_nonneg ε.property.1 _) (pow_nonneg (by linarith [ε.property.2]) _)
  rw [hG]
  set G := ∑ R ∈ Finset.univ.filter good, pE ε ^ R.card * (1 - pE ε) ^ (N - R.card)
  have hsum : ∑ x, P x = 1 := by simpa [tsum_fintype] using P.tsum_coe
  have key : ∀ x, P x * G ≤ ∑ y, (if E y then P x * ∏ e, kk ε (x e) (y e) else 0) := by
    intro x
    by_cases hx : P x = 0
    · rw [hx, zero_mul]; simp
    have hprod : ∀ y : Graph n, ∏ e, kk ε (x e) (y e) =
        ∑ R : Finset (Edge n), (∏ e ∈ R, pE ε * 2⁻¹) *
          ∏ e ∈ Rᶜ, (if x e = y e then 1 - pE ε else 0) := by
      intro y
      rw [← Fintype.prod_add]
      refine Finset.prod_congr rfl fun e _ => ?_
      unfold kk; rw [add_comm]
    calc P x * G
        = P x * ∑ R ∈ Finset.univ.filter good, (pE ε * 2⁻¹) ^ R.card *
            ∑ y : Graph n, ∏ e ∈ Rᶜ, (if x e = y e then 1 - pE ε else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [sum_prod_compl, ← mul_assoc, ← mul_pow, mul_assoc, ENNReal.inv_mul_cancel
            (by norm_num) (by norm_num), mul_one]
      _ ≤ P x * ∑ R : Finset (Edge n), (pE ε * 2⁻¹) ^ R.card *
            ∑ y : Graph n, (if E y then ∏ e ∈ Rᶜ, (if x e = y e then 1 - pE ε else 0) else 0) := by
          gcongr
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ good]
          refine le_add_right (le_of_eq (Finset.sum_congr rfl fun R hR => ?_))
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : E y
          · rw [if_pos hy]
          · rw [if_neg hy]
            refine Finset.prod_eq_zero_iff.2 ?_
            by_contra hc
            push Not at hc
            apply hy
            refine h x hx R (Finset.mem_filter.1 hR).2 y fun e he => ?_
            have := hc e (Finset.mem_compl.2 he)
            by_contra hne
            exact this (if_neg (Ne.symm hne))
      _ = ∑ y, (if E y then P x * ∏ e, kk ε (x e) (y e) else 0) := by
          simp only [hprod, Finset.prod_const, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : E y
          · simp only [hy, if_true]
          · simp only [hy, if_false, mul_zero, Finset.sum_const_zero]
  calc G = ∑ x, P x * G := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ x, ∑ y, (if E y then P x * ∏ e, kk ε (x e) (y e) else 0) :=
        Finset.sum_le_sum fun x _ => key x
    _ = probE (noise ε P) E := by
        rw [Finset.sum_comm]; unfold probE
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [noise_apply]
        by_cases hy : E y
        · simp only [hy, if_true]
        · simp only [hy, if_false, Finset.sum_const_zero]

end PLTNoise

open Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

namespace PLTCheb
open MaoLowDegree.Counterexample

variable {α : Type*} [Fintype α]

def w (ε : ℝ) (R : Finset α) : ℝ := ε ^ R.card * (1 - ε) ^ (Fintype.card α - R.card)

lemma w_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (R : Finset α) : 0 ≤ w ε R :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma sum_w_disj (ε : ℝ) (S : Finset α) :
    ∑ R : Finset α, w ε R * (if Disjoint S R then 1 else 0) = (1 - ε) ^ S.card := by
  have h := Fintype.prod_add (fun a => if a ∈ S then (0 : ℝ) else ε) (fun _ => 1 - ε)
  have hL : ∏ a, ((if a ∈ S then (0 : ℝ) else ε) + (1 - ε)) = (1 - ε) ^ S.card := by
    have : ∀ a, ((if a ∈ S then (0 : ℝ) else ε) + (1 - ε)) = if a ∈ S then 1 - ε else 1 := by
      intro a; split_ifs <;> ring
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; simp
  rw [hL] at h
  rw [h]
  refine Finset.sum_congr rfl fun R _ => ?_
  unfold w
  rw [Finset.prod_const, Finset.card_compl]
  by_cases hd : Disjoint S R
  · rw [if_pos hd, mul_one]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => ε), Finset.prod_const]
    intro a ha
    rw [if_neg (Finset.disjoint_right.1 hd ha)]
  · rw [if_neg hd, mul_zero]
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨a, haS, haR⟩ := hd
    rw [Finset.prod_eq_zero (f := fun a => if a ∈ S then (0 : ℝ) else ε) haR (by simp [haS]), zero_mul]

lemma sum_w (ε : ℝ) : ∑ R : Finset α, w ε R = 1 := by
  have := sum_w_disj (α := α) ε ∅
  simp only [Finset.disjoint_empty_left, if_true, mul_one, Finset.card_empty, pow_zero] at this
  exact this

lemma cheb {ι : Type*} (s : Finset ι) (wt f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ wt i)
    (h1 : ∑ i ∈ s, wt i = 1) (μ : ℝ) (hμ : 0 < μ) (hm : ∑ i ∈ s, wt i * f i = μ)
    (h2 : ∑ i ∈ s, wt i * f i ^ 2 ≤ μ + μ ^ 2) :
    ∑ i ∈ s, wt i * (if f i ≤ μ / 2 then 1 else 0) ≤ 4 / μ := by
  have hpt : ∀ i ∈ s, wt i * (if f i ≤ μ / 2 then 1 else 0) ≤ 4 / μ ^ 2 * (wt i * (f i - μ) ^ 2) := by
    intro i hi
    split_ifs with hf
    · have h3 : (μ / 2) ^ 2 ≤ (f i - μ) ^ 2 := by nlinarith
      have h4 : 1 ≤ 4 / μ ^ 2 * (f i - μ) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      nlinarith [hw i hi]
    · rw [mul_zero]; exact mul_nonneg (by positivity) (mul_nonneg (hw i hi) (sq_nonneg _))
  have hvar : ∑ i ∈ s, wt i * (f i - μ) ^ 2 ≤ μ := by
    have : ∑ i ∈ s, wt i * (f i - μ) ^ 2 =
        ∑ i ∈ s, wt i * f i ^ 2 - 2 * μ * ∑ i ∈ s, wt i * f i + μ ^ 2 * ∑ i ∈ s, wt i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, hm, h1]; nlinarith
  calc ∑ i ∈ s, wt i * (if f i ≤ μ / 2 then 1 else 0)
      ≤ ∑ i ∈ s, 4 / μ ^ 2 * (wt i * (f i - μ) ^ 2) := Finset.sum_le_sum hpt
    _ = 4 / μ ^ 2 * ∑ i ∈ s, wt i * (f i - μ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 / μ ^ 2 * μ := by gcongr
    _ = 4 / μ := by field_simp

variable {ι : Type*} [Fintype ι]

def cnt (A : ι → Finset α) (R : Finset α) : ℕ := (Finset.univ.filter fun j => Disjoint (A j) R).card

lemma cnt_cast (A : ι → Finset α) (R : Finset α) :
    (cnt A R : ℝ) = ∑ j, (if Disjoint (A j) R then (1 : ℝ) else 0) := by
  unfold cnt; rw [Finset.card_filter]; push_cast; rfl

lemma clean_tail (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (A : ι → Finset α)
    (hA : ∀ j j', j ≠ j' → Disjoint (A j) (A j'))
    (hμ : 0 < ∑ j, (1 - ε) ^ (A j).card) :
    ∑ R : Finset α, w ε R *
        (if (cnt A R : ℝ) ≤ (∑ j, (1 - ε) ^ (A j).card) / 2 then 1 else 0)
      ≤ 4 / ∑ j, (1 - ε) ^ (A j).card := by
  set μ := ∑ j, (1 - ε) ^ (A j).card
  apply cheb Finset.univ (w ε) (fun R => (cnt A R : ℝ)) (fun R _ => w_nonneg h0 h1 R) (sum_w ε) μ hμ
  · simp only [cnt_cast, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact sum_w_disj ε (A j)
  · have hq : ∀ j, 0 ≤ (1 - ε) ^ (A j).card := fun j => pow_nonneg (by linarith) _
    have hsq : ∀ R : Finset α, w ε R * (cnt A R : ℝ) ^ 2 =
        ∑ j, ∑ j', w ε R * (if Disjoint (A j ∪ A j') R then 1 else 0) := by
      intro R
      rw [cnt_cast, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases h1 : Disjoint (A j) R <;> by_cases h2 : Disjoint (A j') R <;>
        simp [h1, h2, Finset.disjoint_union_left]
    simp only [hsq]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := Finset α)]
    simp only [sum_w_disj]
    calc ∑ j, ∑ j', (1 - ε) ^ (A j ∪ A j').card
        ≤ ∑ j, ∑ j', ((if j = j' then (1 - ε) ^ (A j).card else 0) +
            (1 - ε) ^ (A j).card * (1 - ε) ^ (A j').card) := by
          gcongr with j _ j' _
          by_cases hjj : j = j'
          · subst hjj; rw [Finset.union_self, if_pos rfl]
            exact le_add_of_nonneg_right (mul_nonneg (hq j) (hq j))
          · rw [if_neg hjj, zero_add, Finset.card_union_of_disjoint (hA j j' hjj), pow_add]
      _ = μ + μ ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rfl

end PLTCheb

open Classical
noncomputable section
set_option autoImplicit false

namespace PLTDet
open MaoLowDegree.Counterexample

abbrev Pt (r m : ℕ) := Fin r → Vec m

def mono {r m : ℕ} (S : Finset (Fin r × Fin m)) (z : Pt r m) : F₂ := ∏ p ∈ S, z p.1 p.2

abbrev Idx (r m d : ℕ) := {S : Finset (Fin r × Fin m) // S.card ≤ d}

def Poly (r m d : ℕ) : Submodule F₂ (Pt r m → F₂) :=
  Submodule.span F₂ (Set.range (fun S : Idx r m d => mono S.1))

lemma f2_cases (a : F₂) : a = 0 ∨ a = 1 := by fin_cases a; exacts [Or.inl rfl, Or.inr rfl]

lemma mono_eq {r m : ℕ} (S : Finset (Fin r × Fin m)) (z : Pt r m) :
    mono S z = if ∀ p ∈ S, z p.1 p.2 = 1 then 1 else 0 := by
  unfold mono
  split_ifs with h
  · exact Finset.prod_eq_one h
  · push Not at h
    obtain ⟨p, hp, hne⟩ := h
    exact Finset.prod_eq_zero hp ((f2_cases _).resolve_right hne)

lemma mono_mul {r m : ℕ} (S S' : Finset (Fin r × Fin m)) :
    (mono S * mono S' : Pt r m → F₂) = mono (S ∪ S') := by
  funext z
  simp only [Pi.mul_apply, mono_eq]
  by_cases h1 : ∀ p ∈ S, z p.1 p.2 = 1 <;> by_cases h2 : ∀ p ∈ S', z p.1 p.2 = 1
  · rw [if_pos h1, if_pos h2, if_pos, mul_one]
    intro p hp; rcases Finset.mem_union.1 hp with hp | hp; exacts [h1 p hp, h2 p hp]
  · rw [if_pos h1, if_neg h2, if_neg, mul_zero]
    intro h; exact h2 fun p hp => h p (Finset.mem_union_right _ hp)
  · rw [if_neg h1, zero_mul, if_neg]
    intro h; exact h1 fun p hp => h p (Finset.mem_union_left _ hp)
  · rw [if_neg h1, zero_mul, if_neg]
    intro h; exact h1 fun p hp => h p (Finset.mem_union_left _ hp)

lemma poly_mul {r m a b : ℕ} {f g : Pt r m → F₂} (hf : f ∈ Poly r m a) (hg : g ∈ Poly r m b) :
    f * g ∈ Poly r m (a + b) := by
  have h : f * g ∈ Poly r m a * Poly r m b := Submodule.mul_mem_mul hf hg
  unfold Poly at h
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨u, ⟨S, rfl⟩, v, ⟨S', rfl⟩, rfl⟩
  exact Submodule.subset_span
    ⟨⟨S.1 ∪ S'.1, (Finset.card_union_le _ _).trans (add_le_add S.2 S'.2)⟩, (mono_mul _ _).symm⟩

lemma poly_mono {r m a b : ℕ} (h : a ≤ b) : Poly r m a ≤ Poly r m b := by
  unfold Poly
  apply Submodule.span_mono
  rintro _ ⟨S, rfl⟩
  exact ⟨⟨S.1, S.2.trans h⟩, rfl⟩

lemma one_mem {r m : ℕ} : (1 : Pt r m → F₂) ∈ Poly r m 0 := by
  refine Submodule.subset_span ⟨⟨∅, by simp⟩, ?_⟩
  funext z; simp [mono]

lemma poly_prod {r m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Pt r m → F₂) (a : ℕ)
    (hf : ∀ i ∈ s, f i ∈ Poly r m a) : (∏ i ∈ s, f i) ∈ Poly r m (a * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ, add_comm]
    exact poly_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma tensorMono_mem {r m : ℕ} (J : Fin r → Fin m) :
    (fun z : Pt r m => tensorMono z J) ∈ Poly r m r := by
  refine Submodule.subset_span ⟨⟨Finset.univ.image (fun b => (b, J b)), ?_⟩, ?_⟩
  · exact (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
  · funext z
    show ∏ p ∈ Finset.univ.image (fun b => (b, J b)), z p.1 p.2 = ∏ b, z b (J b)
    rw [Finset.prod_image]
    intro b _ b' _ h
    exact (Prod.ext_iff.1 h).1

lemma tPhi_mem {r m K : ℕ} (coef : Fin K → (Fin r → Fin m) → F₂) (k : Fin K) :
    (fun z : Pt r m => tPhi coef z k) ∈ Poly r m r := by
  have h : (fun z : Pt r m => tPhi coef z k) = ∑ J, coef k J • (fun z : Pt r m => tensorMono z J) := by
    funext z; simp [tPhi, Finset.sum_apply, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ (tensorMono_mem J)

lemma af_symm {K : ℕ} (c : FormBits K) (u w : Vec K) :
    alternatingForm c u w = alternatingForm c w u := by
  unfold alternatingForm
  refine Finset.sum_congr rfl fun e _ => by ring

lemma form_mem {r m K : ℕ} (coef : Fin K → (Fin r → Fin m) → F₂) (c : FormBits K) (u : Vec K) :
    (fun z : Pt r m => alternatingForm c u (tPhi coef z)) ∈ Poly r m r := by
  have h : (fun z : Pt r m => alternatingForm c u (tPhi coef z)) =
      ∑ e : Edge K, ((c e * u e.val.1) • (fun z : Pt r m => tPhi coef z e.val.2) +
        (c e * u e.val.2) • (fun z : Pt r m => tPhi coef z e.val.1)) := by
    funext z
    simp only [alternatingForm, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun e _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (tPhi_mem coef _)) (Submodule.smul_mem _ _ (tPhi_mem coef _))

lemma orderedEdge_val {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    (orderedEdge a b h).val = if a < b then (a, b) else (b, a) := by
  unfold orderedEdge; split_ifs <;> rfl

lemma edgeAt_planted {n K : ℕ} (v : Fin n → Vec K) (c : FormBits K) (π : Equiv.Perm (Fin n))
    (i j : ℕ) (hij : i < j) (hj : j < n) :
    edgeAt (relabel π (vecGraph v c)) i j =
      decide (alternatingForm c (v (π.symm ⟨i, hij.trans hj⟩)) (v (π.symm ⟨j, hj⟩)) = 1) := by
  have hi : i < n := hij.trans hj
  have hne : i ≠ j := hij.ne
  unfold edgeAt
  rw [dif_pos hi, dif_pos hj, dif_pos hne]
  have hoe : ∀ h', orderedEdge (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ h' = ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩ := by
    intro h'
    unfold orderedEdge; rw [dif_pos (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij)]
  rw [hoe]
  unfold relabel vecGraph
  simp only
  by_cases hab : π.symm ⟨i, hi⟩ < π.symm ⟨j, hj⟩
  · simp only [orderedEdge_val, hab, if_true]
  · simp only [orderedEdge_val, hab, if_false]
    rw [af_symm]

lemma f2_ite_decide (a : F₂) : (if decide (a = 1) = true then (1 : F₂) else 0) = a := by
  fin_cases a <;> rfl

lemma idx_lt (s t b c : ℕ) (hb : b < s) (hc0 : c ≠ 0) (hc : c ≤ t) : b * t + c - 1 < s * t := by
  have h : (b + 1) * t ≤ s * t := Nat.mul_le_mul_right _ hb
  rw [Nat.succ_mul] at h; omega

theorem det {r n : ℕ} (B : ℕ) (D : TData r n) (c : FormBits D.K) (π : Equiv.Perm (Fin n))
    (y : Graph n) (hTN : tlAnchors B n + tlCols n ≤ n)
    (hcnt : Fintype.card (Idx r D.m (r * tlS B n)) <
      (Finset.univ.filter (fun j : Fin (tlCols n) => ∀ i < tlAnchors B n,
        edgeAt y i (tlAnchors B n + j.val) =
          edgeAt (relabel π (vecGraph D.vecs c)) i (tlAnchors B n + j.val))).card) :
    tlTest B y = true := by
  set T := tlAnchors B n with hT
  set N0 := tlCols n with hN0
  set s := tlS B n with hs
  set x := relabel π (vecGraph D.vecs c) with hx
  let G : ℕ → Pt r D.m → F₂ := fun i z =>
    if hi : i < n then alternatingForm c (D.vecs (π.symm ⟨i, hi⟩)) (tPhi D.coef z) else 0
  have hG : ∀ i, G i ∈ Poly r D.m r := by
    intro i
    by_cases hi : i < n
    · have : G i = fun z => alternatingForm c (D.vecs (π.symm ⟨i, hi⟩)) (tPhi D.coef z) := by
        funext z; simp only [G, dif_pos hi]
      rw [this]; exact form_mem _ _ _
    · have : G i = 0 := by funext z; simp only [G, dif_neg hi, Pi.zero_apply]
      rw [this]; exact Submodule.zero_mem _
  let Λ : (Fin s → Fin (2 ^ B)) → Pt r D.m → F₂ := fun cc z =>
    ∏ b : Fin s, if (cc b).val = 0 then 1 else G (b.val * (2 ^ B - 1) + (cc b).val - 1) z
  have hΛ : ∀ cc, Λ cc ∈ Poly r D.m (r * s) := by
    intro cc
    have e1 : Λ cc = ∏ b : Fin s, (fun z : Pt r D.m =>
        if (cc b).val = 0 then (1 : F₂) else G (b.val * (2 ^ B - 1) + (cc b).val - 1) z) := by
      funext z; simp only [Λ, Finset.prod_apply]
    rw [e1]
    have := poly_prod (Finset.univ : Finset (Fin s)) (fun b => fun z : Pt r D.m =>
        if (cc b).val = 0 then (1 : F₂) else G (b.val * (2 ^ B - 1) + (cc b).val - 1) z) r ?_
    · simpa using this
    · intro b _
      by_cases h0 : (cc b).val = 0
      · have : (fun z : Pt r D.m => if (cc b).val = 0 then (1 : F₂) else
            G (b.val * (2 ^ B - 1) + (cc b).val - 1) z) = 1 := by
          funext z; simp [h0]
        rw [this]; exact poly_mono (Nat.zero_le _) one_mem
      · have : (fun z : Pt r D.m => if (cc b).val = 0 then (1 : F₂) else
            G (b.val * (2 ^ B - 1) + (cc b).val - 1) z) = G (b.val * (2 ^ B - 1) + (cc b).val - 1) := by
          funext z; simp [h0]
        rw [this]; exact hG _
  set J := Finset.univ.filter (fun j : Fin N0 => ∀ i < T,
        edgeAt y i (T + j.val) = edgeAt x i (T + j.val)) with hJ
  have hclean : ∀ j ∈ J, tlLift B s (tlColumn B y j.val) =
      fun cc => Λ cc (D.pts (π.symm ⟨T + j.val, by have := j.2; omega⟩)) := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    funext cc
    unfold tlLift
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs with h0
    · rfl
    · have hlt : b.val * (2 ^ B - 1) + (cc b).val - 1 < T := by
        rw [hT]; unfold tlAnchors
        exact idx_lt _ _ _ _ b.2 h0 (by have := (cc b).2; omega)
      have hTj : T + j.val < n := by have := j.2; omega
      unfold tlColumn
      rw [← hT, hj' _ hlt, hx, edgeAt_planted _ _ _ _ _ (by omega) hTj, f2_ite_decide]
      simp only [G, dif_pos (show b.val * (2 ^ B - 1) + (cc b).val - 1 < n by omega)]
      rfl
  choose α hα using fun cc => (Submodule.mem_span_range_iff_exists_fun F₂).1 (hΛ cc)
  let Φ := Matrix.mulVecLin (Matrix.of fun cc (S : Idx r D.m (r * s)) => α cc S)
  set W := Submodule.span F₂ (Set.range (fun z : Pt r D.m => fun cc => Λ cc z)) with hW
  have hWΦ : W ≤ LinearMap.range Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨fun S => mono S.1 z, ?_⟩
    funext cc
    simp only [Φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← hα cc]
    simp [Finset.sum_apply, smul_eq_mul]
  have hdim : Module.finrank F₂ W ≤ Fintype.card (Idx r D.m (r * s)) := by
    calc Module.finrank F₂ W ≤ Module.finrank F₂ (LinearMap.range Φ) := Submodule.finrank_mono hWΦ
      _ ≤ Module.finrank F₂ (Idx r D.m (r * s) → F₂) := LinearMap.finrank_range_le _
      _ = _ := Module.finrank_fintype_fun_eq_card F₂
  unfold tlTest
  rw [if_pos hTN]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro hli
  have hli' := hli.comp (Subtype.val : J → Fin N0) Subtype.val_injective
  have hrk := finrank_span_eq_card hli'
  have hsub : Submodule.span F₂ (Set.range ((fun j : Fin N0 => tlLift B s (tlColumn B y j.val)) ∘
      (Subtype.val : J → Fin N0))) ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    simp only [Function.comp]
    rw [hclean j.1 j.2]
    exact Submodule.subset_span ⟨_, rfl⟩
  have h1 := (Submodule.finrank_mono hsub).trans hdim
  rw [hrk, Fintype.card_coe] at h1
  omega

end PLTDet

open Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

namespace PLTCore
open MaoLowDegree.Counterexample

def Acol {n : ℕ} (T N0 : ℕ) (j : Fin N0) : Finset (Edge n) :=
  Finset.univ.filter (fun e : Edge n => e.val.1.val < T ∧ e.val.2.val = T + j.val)

lemma Acol_card_le {n T N0 : ℕ} (j : Fin N0) : (Acol (n := n) T N0 j).card ≤ T := by
  have : (Acol (n := n) T N0 j).card ≤ (Finset.range T).card := by
    apply Finset.card_le_card_of_injOn (fun e : Edge n => e.val.1.val)
    · intro e he
      simp only [Acol, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
      simp [he.1]
    · intro e he e' he' h
      simp only [Acol, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
      apply Subtype.ext; apply Prod.ext
      · exact Fin.ext h
      · apply Fin.ext; omega
  simpa using this

lemma Acol_disj {n T N0 : ℕ} (j j' : Fin N0) (h : j ≠ j') :
    Disjoint (Acol (n := n) T N0 j) (Acol T N0 j') := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [Acol, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  exact h (Fin.ext (by omega))

lemma clean_of_disj {n T N0 : ℕ} (x y : Graph n) (R : Finset (Edge n)) (j : Fin N0)
    (hd : Disjoint (Acol T N0 j) R) (hy : ∀ e, e ∉ R → y e = x e) (i : ℕ) (hi : i < T) :
    edgeAt y i (T + j.val) = edgeAt x i (T + j.val) := by
  unfold edgeAt
  by_cases h1 : i < n
  · by_cases h2 : T + j.val < n
    · have hne : i ≠ T + j.val := by omega
      rw [dif_pos h1, dif_pos h2, dif_pos hne, dif_pos h1, dif_pos h2, dif_pos hne]
      apply hy
      intro hR
      have hlt : (⟨i, h1⟩ : Fin n) < ⟨T + j.val, h2⟩ := by
        rw [Fin.lt_def]; simp only; omega
      have hmem : orderedEdge (⟨i, h1⟩ : Fin n) ⟨T + j.val, h2⟩ (ne_of_lt hlt) ∈ Acol T N0 j := by
        unfold orderedEdge
        rw [dif_pos hlt]
        simp [Acol, hi]
      exact Finset.disjoint_left.1 hd hmem hR
    · rw [dif_pos h1, dif_neg h2, dif_pos h1, dif_neg h2]
  · rw [dif_neg h1, dif_neg h1]

lemma vecLaw_supp {n K : ℕ} (v : Fin n → Vec K) (x : Graph n) (hx : vecLaw v x ≠ 0) :
    ∃ c π, x = relabel π (vecGraph v c) := by
  have : x ∈ (vecLaw v).support := (PMF.mem_support_iff _ _).2 hx
  unfold vecLaw at this
  rw [PMF.mem_support_bind_iff] at this
  obtain ⟨c, _, hc⟩ := this
  rw [PMF.support_map] at hc
  obtain ⟨π, _, hπ⟩ := hc
  exact ⟨c, π, hπ.symm⟩

lemma probE_le_one {α : Type} [Fintype α] (p : PMF α) (E : α → Prop) : probE p E ≤ 1 := by
  unfold probE
  calc ∑ x, (if E x then p x else 0) ≤ ∑ x, p x :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> simp
    _ = 1 := by simpa [tsum_fintype] using p.tsum_coe

theorem core {r n : ℕ} (B : ℕ) (ε : Rate) (D : TData r n)
    (hTN : tlAnchors B n + tlCols n ≤ n)
    (hpos : 0 < (tlCols n : ℝ) * (1 - ε.val) ^ tlAnchors B n)
    (hcard : (Fintype.card (PLTDet.Idx r D.m (r * tlS B n)) : ℝ) ≤
      (tlCols n : ℝ) * (1 - ε.val) ^ tlAnchors B n / 2) :
    1 - 4 / ((tlCols n : ℝ) * (1 - ε.val) ^ tlAnchors B n) ≤
      prob (noise ε (vecLaw D.vecs)) (fun Y => tlTest B Y = true) := by
  set T := tlAnchors B n with hT
  set N0 := tlCols n with hN0
  set μ' := (N0 : ℝ) * (1 - ε.val) ^ T with hμ'
  have he0 := ε.property.1
  have he1 := ε.property.2
  let A : Fin N0 → Finset (Edge n) := Acol T N0
  set μ := ∑ j, (1 - ε.val) ^ (A j).card with hμdef
  have hμ : μ' ≤ μ := by
    calc μ' = ∑ j : Fin N0, (1 - ε.val) ^ T := by simp [μ']
      _ ≤ μ := Finset.sum_le_sum fun j _ =>
        pow_le_pow_of_le_one (by linarith) (by linarith) (Acol_card_le j)
  have hμpos : 0 < μ := lt_of_lt_of_le hpos hμ
  have htail := PLTCheb.clean_tail ε.val he0 he1 A (fun j j' h => Acol_disj j j' h) hμpos
  let good : Finset (Edge n) → Prop := fun R => ¬ ((PLTCheb.cnt A R : ℝ) ≤ μ / 2)
  have hgood : ∀ x, vecLaw D.vecs x ≠ 0 → ∀ R, good R → ∀ y : Graph n,
      (∀ e, e ∉ R → y e = x e) → tlTest B y = true := by
    intro x hx R hR y hy
    obtain ⟨c, π, rfl⟩ := vecLaw_supp _ x hx
    apply PLTDet.det B D c π y hTN
    have hlt : (Fintype.card (PLTDet.Idx r D.m (r * tlS B n)) : ℝ) < PLTCheb.cnt A R := by
      simp only [good, not_le] at hR; linarith
    have hlt' : Fintype.card (PLTDet.Idx r D.m (r * tlS B n)) < PLTCheb.cnt A R := by
      exact_mod_cast hlt
    have hle : PLTCheb.cnt A R ≤ (Finset.univ.filter (fun j : Fin N0 => ∀ i < T,
        edgeAt y i (T + j.val) = edgeAt (relabel π (vecGraph D.vecs c)) i (T + j.val))).card := by
      unfold PLTCheb.cnt
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro i hi
      exact clean_of_disj _ y R j hj hy i hi
    exact lt_of_lt_of_le hlt' hle
  have hlow := PLTNoise.noise_lower ε (vecLaw D.vecs) (fun Y => tlTest B Y = true) good hgood
  have hsplit : ∑ R ∈ Finset.univ.filter good, PLTNoise.wR ε R =
      1 - ∑ R : Finset (Edge n), PLTCheb.w ε.val R *
        (if (PLTCheb.cnt A R : ℝ) ≤ μ / 2 then 1 else 0) := by
    have h1 := PLTCheb.sum_w (α := Edge n) ε.val
    have hh : (1 : ℝ) - ∑ R : Finset (Edge n), PLTCheb.w ε.val R *
        (if (PLTCheb.cnt A R : ℝ) ≤ μ / 2 then 1 else 0) = ∑ R : Finset (Edge n),
        (PLTCheb.w ε.val R - PLTCheb.w ε.val R *
        (if (PLTCheb.cnt A R : ℝ) ≤ μ / 2 then 1 else 0)) := by
      rw [Finset.sum_sub_distrib, h1]
    rw [Finset.sum_filter, hh]
    refine Finset.sum_congr rfl fun R _ => ?_
    unfold PLTNoise.wR PLTCheb.w
    by_cases hc : (PLTCheb.cnt A R : ℝ) ≤ μ / 2
    · have hg : ¬ good R := fun h => h hc
      rw [if_neg hg, if_pos hc]; ring
    · have hg : good R := hc
      rw [if_pos hg, if_neg hc]; ring
  have hS : 1 - 4 / μ' ≤ ∑ R ∈ Finset.univ.filter good, PLTNoise.wR ε R := by
    rw [hsplit]
    have : 4 / μ ≤ 4 / μ' := div_le_div_of_nonneg_left (by norm_num) hpos hμ
    linarith
  have key := (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (probE_le_one _ _))).1 hlow
  unfold prob
  refine le_trans hS (le_trans (le_of_eq ?_) key)
  congr

end PLTCore

open Classical Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

namespace PLTNum
open MaoLowDegree.Counterexample

lemma card_idx_le (r m d a : ℕ) :
    (Fintype.card (PLTDet.Idx r m d) : ℝ) ≤ (2 : ℝ) ^ (a * d) * (1 + 1 / 2 ^ a) ^ (r * m) := by
  set K : ℝ := 2 ^ a with hKdef
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hK0 : 0 < K := by positivity
  rw [Fintype.card_subtype]
  have h1 : ((Finset.univ.filter fun S : Finset (Fin r × Fin m) => S.card ≤ d).card : ℝ) ≤
      ∑ S : Finset (Fin r × Fin m), K ^ d * (1 / K) ^ S.card := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with h
    · rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ hK h
    · positivity
  have h2 : ∑ S : Finset (Fin r × Fin m), K ^ d * (1 / K) ^ S.card = K ^ d * (1 / K + 1) ^ (r * m) := by
    rw [← Finset.mul_sum]
    congr 1
    have := Finset.sum_pow_mul_eq_add_pow (1 / K) (1 : ℝ) (Finset.univ : Finset (Fin r × Fin m))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at this
    simpa using this
  calc _ ≤ _ := h1
    _ = _ := h2
    _ = _ := by rw [hKdef, ← pow_mul, mul_comm a d]; ring

lemma one_add_pow_le (K N : ℕ) (hK : 0 < K) : ((1 : ℝ) + 1 / K) ^ N ≤ 4 ^ (N / K + 1) := by
  have hb : (1 : ℝ) ≤ 1 + 1 / K := by
    have : (0 : ℝ) ≤ 1 / K := by positivity
    linarith
  have hN : N ≤ K * (N / K + 1) := (Nat.lt_mul_div_succ N hK).le
  have hK' : (K : ℝ) ≠ 0 := by positivity
  calc ((1 : ℝ) + 1 / K) ^ N ≤ (1 + 1 / K) ^ (K * (N / K + 1)) := pow_le_pow_right₀ hb hN
    _ = ((1 + 1 / K) ^ K) ^ (N / K + 1) := pow_mul _ _ _
    _ ≤ 4 ^ (N / K + 1) := by
        gcongr
        calc (1 + 1 / (K : ℝ)) ^ K ≤ (Real.exp (1 / K)) ^ K := by
              gcongr
              linarith [Real.add_one_le_exp (1 / (K : ℝ))]
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; congr 1; field_simp
          _ ≤ 4 := by linarith [Real.exp_one_lt_d9]

lemma two_pow_mul_half (k j : ℕ) : (2 : ℝ) ^ (k + j) * (1 / 2) ^ k = 2 ^ j := by
  rw [pow_add, one_div, inv_pow]
  field_simp

theorem per_n (r M B a : ℕ) (ha : a = 60 * r * M + 1) (hB : 40 * a * r ≤ B)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hq : q ^ (40 * 2 ^ B) = 1 / 2)
    (ε : Rate) (hε : q ≤ 1 - ε.val) (n : ℕ) (D : TData r n)
    (hm : D.m ≤ M * (Nat.log2 n + 1)) (hℓ : 1000 ≤ Nat.log2 n) (hℓB : 2 * B + 8 ≤ Nat.log2 n) :
    1 - 4 / (2 : ℝ) ^ (Nat.log2 n / 20) ≤
      prob (noise ε (vecLaw D.vecs)) (fun Y => tlTest B Y = true) := by
  set ℓ := Nat.log2 n with hℓdef
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hℓdef; simp at hℓdef; omega
  have hn : 2 ^ ℓ ≤ n := Nat.log2_self_le hn0
  set s := tlS B n with hs
  have hs' : s = ℓ / B := rfl
  set T := tlAnchors B n with hT
  have hT' : T = s * (2 ^ B - 1) := rfl
  set N0 := tlCols n with hN0
  have hN0' : N0 = 2 ^ (ℓ / 5) := rfl
  set k := ℓ / 40 + 1 with hk
  have hTk : T ≤ 40 * 2 ^ B * k := by
    have h1 : s ≤ ℓ := by rw [hs']; exact Nat.div_le_self _ _
    have h2 : 2 ^ B - 1 ≤ 2 ^ B := Nat.sub_le _ _
    have h3 : ℓ ≤ 40 * k := by omega
    calc T = s * (2 ^ B - 1) := hT'
      _ ≤ ℓ * 2 ^ B := Nat.mul_le_mul h1 h2
      _ ≤ (40 * k) * 2 ^ B := Nat.mul_le_mul_right _ h3
      _ = 40 * 2 ^ B * k := by ring
  have hpowT : (1 / 2 : ℝ) ^ k ≤ (1 - ε.val) ^ T := by
    calc (1 / 2 : ℝ) ^ k = (q ^ (40 * 2 ^ B)) ^ k := by rw [hq]
      _ = q ^ (40 * 2 ^ B * k) := (pow_mul _ _ _).symm
      _ ≤ q ^ T := pow_le_pow_of_le_one hq0.le hq1 hTk
      _ ≤ (1 - ε.val) ^ T := pow_le_pow_left₀ hq0.le hε T
  set d := r * s with hd
  set Q := r * D.m / 2 ^ a with hQ
  have hard : 40 * (a * d) ≤ ℓ := by
    have : 40 * a * r * s ≤ B * s := Nat.mul_le_mul_right _ hB
    have h2 : B * s ≤ ℓ := by rw [hs', mul_comm]; exact Nat.div_mul_le_self _ _
    calc 40 * (a * d) = 40 * a * r * s := by rw [hd]; ring
      _ ≤ ℓ := this.trans h2
  have hQb : 60 * Q ≤ ℓ + 1 := by
    have h1 : Q * 2 ^ a ≤ r * D.m := Nat.div_mul_le_self _ _
    have h2 : a < 2 ^ a := Nat.lt_two_pow_self
    have h3 : r * D.m ≤ r * (M * (ℓ + 1)) := Nat.mul_le_mul_left _ hm
    have h4 : Q * (60 * r * M + 1) ≤ r * M * (ℓ + 1) := by
      calc Q * (60 * r * M + 1) ≤ Q * 2 ^ a := Nat.mul_le_mul_left _ (by omega)
        _ ≤ r * (M * (ℓ + 1)) := h1.trans h3
        _ = r * M * (ℓ + 1) := by ring
    by_contra hc
    push Not at hc
    nlinarith
  set E := a * d + 2 * (Q + 1) with hE
  have hexp : E + k + 1 + ℓ / 20 ≤ ℓ / 5 := by omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hexp
  have hμ' : (2 : ℝ) ^ (E + 1 + ℓ / 20 + t) ≤ (N0 : ℝ) * (1 - ε.val) ^ T := by
    rw [hN0']; push_cast
    calc (2 : ℝ) ^ (E + 1 + ℓ / 20 + t) = 2 ^ (k + (E + 1 + ℓ / 20 + t)) * (1 / 2) ^ k :=
          (two_pow_mul_half _ _).symm
      _ = 2 ^ (ℓ / 5) * (1 / 2) ^ k := by congr 2; omega
      _ ≤ 2 ^ (ℓ / 5) * (1 - ε.val) ^ T := by gcongr
  have hpos : 0 < (N0 : ℝ) * (1 - ε.val) ^ T := lt_of_lt_of_le (by positivity) hμ'
  have hcard : (Fintype.card (PLTDet.Idx r D.m (r * s)) : ℝ) ≤ (N0 : ℝ) * (1 - ε.val) ^ T / 2 := by
    have c1 := card_idx_le r D.m d a
    have c2 := one_add_pow_le (2 ^ a) (r * D.m) (by positivity)
    push_cast at c2
    have c3 : (Fintype.card (PLTDet.Idx r D.m (r * s)) : ℝ) ≤ 2 ^ E := by
      calc _ ≤ _ := c1
        _ ≤ (2 : ℝ) ^ (a * d) * 4 ^ (Q + 1) := by gcongr
        _ = 2 ^ E := by
            rw [hE, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    have c4 : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (E + 1 + ℓ / 20 + t) / 2 := by
      rw [le_div_iff₀ (by norm_num), ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hTN : T + N0 ≤ n := by
    have hu : ℓ ≤ 2 ^ (ℓ / 2 + 1) := by
      have := @Nat.lt_two_pow_self (ℓ / 2)
      rw [pow_succ]; omega
    have h1 : T ≤ 2 ^ (ℓ - 2) := by
      calc T = s * (2 ^ B - 1) := hT'
        _ ≤ ℓ * 2 ^ B := Nat.mul_le_mul (by rw [hs']; exact Nat.div_le_self _ _) (Nat.sub_le _ _)
        _ ≤ 2 ^ (ℓ / 2 + 1) * 2 ^ B := Nat.mul_le_mul_right _ hu
        _ = 2 ^ (ℓ / 2 + 1 + B) := by rw [← pow_add]
        _ ≤ 2 ^ (ℓ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : N0 ≤ 2 ^ (ℓ - 2) := by
      rw [hN0']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (ℓ - 2) + 2 ^ (ℓ - 2) ≤ 2 ^ ℓ := by
      have : 2 ^ ℓ = 2 ^ (ℓ - 2) * 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      omega
    omega
  have hcore := PLTCore.core B ε D hTN hpos hcard
  have hge : (2 : ℝ) ^ (ℓ / 20) ≤ (N0 : ℝ) * (1 - ε.val) ^ T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hμ'
  have : 4 / ((N0 : ℝ) * (1 - ε.val) ^ T) ≤ 4 / (2 : ℝ) ^ (ℓ / 20) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
  linarith

lemma tendsto_log2 : Tendsto (fun n : ℕ => Nat.log2 n / 20) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro L
  refine ⟨2 ^ (20 * L), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := 20 * L); omega
  have := (Nat.le_log2 hn0).2 hn
  omega

lemma tendsto_lower : Tendsto (fun n : ℕ => 1 - 4 / (2 : ℝ) ^ (Nat.log2 n / 20)) atTop (nhds 1) := by
  have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h2 : Tendsto (fun k : ℕ => 4 / (2 : ℝ) ^ k) atTop (nhds 0) :=
    Tendsto.div_atTop tendsto_const_nhds h1
  have h3 := (h2.comp tendsto_log2)
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  simpa using h4

lemma prob_le_one {α : Type} [Fintype α] (p : PMF α) (E : α → Prop) : prob p E ≤ 1 := by
  unfold prob
  have := PLTCore.probE_le_one p E
  have h := ENNReal.toReal_mono ENNReal.one_ne_top this
  simpa using h

end PLTNum

open MaoLowDegree.Counterexample in
theorem solution (r M : ℕ) (hr : 1 ≤ r) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B ≥ B₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : Rate, ε.val ≤ ε₀ → ∀ Dfam : (n : ℕ) → TData r n,
        (∀ᶠ n : ℕ in atTop, (Dfam n).m ≤ M * (Nat.log2 n + 1)) →
        Tendsto (fun n => prob (noise ε (vecLaw (Dfam n).vecs)) (fun Y => tlTest B Y = true))
          atTop (nhds 1) := by
  set a := 60 * r * M + 1 with ha
  refine ⟨40 * a * r, by have : 1 ≤ a := by omega
                         nlinarith, fun B hB => ?_⟩
  set q : ℝ := Real.exp (-(Real.log 2) / (40 * 2 ^ B)) with hqdef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1' : q < 1 := by
    rw [hqdef, ← Real.exp_zero, Real.exp_lt_exp]
    have : (0 : ℝ) < 40 * 2 ^ B := by positivity
    exact div_neg_of_neg_of_pos (by linarith) this
  have hq : q ^ (40 * 2 ^ B) = 1 / 2 := by
    rw [hqdef, ← Real.exp_nat_mul]
    have : ((40 * 2 ^ B : ℕ) : ℝ) * (-Real.log 2 / (40 * 2 ^ B)) = -Real.log 2 := by
      push_cast; field_simp
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨1 - q, by linarith, by linarith, fun ε hε Dfam hm => ?_⟩
  have hε' : q ≤ 1 - ε.val := by linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' PLTNum.tendsto_lower tendsto_const_nhds
  · have hev : ∀ᶠ n : ℕ in atTop, 1000 ≤ Nat.log2 n ∧ 2 * B + 8 ≤ Nat.log2 n := by
      have := PLTNum.tendsto_log2.eventually_ge_atTop (1000 + 2 * B + 8)
      filter_upwards [this] with n hn
      constructor <;> omega
    filter_upwards [hm, hev] with n hn hn'
    exact PLTNum.per_n r M B a ha hB q hq0 hq1'.le hq ε hε' n (Dfam n) hn hn'.1 hn'.2
  · exact Eventually.of_forall fun n => PLTNum.prob_le_one _ _

