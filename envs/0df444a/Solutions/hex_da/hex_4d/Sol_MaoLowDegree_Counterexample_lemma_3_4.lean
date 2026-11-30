-- Prove2me | solution 1 for MaoLowDegree.Counterexample.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:26:29.996123+00:00
-- url     : https://prove2.me/submissions/77321793-0699-4ec9-9363-2f292b628e44

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_ae.hex_16.Def_MaoLowDegree_Counterexample_computationalClaims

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

open Classical
noncomputable section
set_option autoImplicit false

namespace PLTL34
open MaoLowDegree.Counterexample

lemma monomial_eq {m : ℕ} (S : Finset (Fin m)) (z : Vec m) :
    monomial S z = if ∀ i ∈ S, z i = 1 then 1 else 0 := by
  unfold monomial
  split_ifs with h
  · exact Finset.prod_eq_one h
  · push Not at h
    obtain ⟨p, hp, hne⟩ := h
    exact Finset.prod_eq_zero hp ((PLTDet.f2_cases _).resolve_right hne)

lemma monomial_mul {m : ℕ} (S S' : Finset (Fin m)) :
    (monomial S * monomial S' : Vec m → F₂) = monomial (S ∪ S') := by
  funext z
  simp only [Pi.mul_apply, monomial_eq]
  by_cases h1 : ∀ i ∈ S, z i = 1 <;> by_cases h2 : ∀ i ∈ S', z i = 1
  · rw [if_pos h1, if_pos h2, if_pos, mul_one]
    intro p hp; rcases Finset.mem_union.1 hp with hp | hp; exacts [h1 p hp, h2 p hp]
  · rw [if_pos h1, if_neg h2, if_neg, mul_zero]
    intro h; exact h2 fun p hp => h p (Finset.mem_union_right _ hp)
  · rw [if_neg h1, zero_mul, if_neg]
    intro h; exact h1 fun p hp => h p (Finset.mem_union_left _ hp)
  · rw [if_neg h1, zero_mul, if_neg]
    intro h; exact h1 fun p hp => h p (Finset.mem_union_left _ hp)

lemma RM_eq (m d : ℕ) : RM m d = Submodule.span F₂ (Set.range (fun S : Monomials m d => monomial S.val)) := by
  unfold RM
  congr 1
  ext f
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨⟨S, hS⟩, rfl⟩
  · rintro ⟨S, rfl⟩; exact ⟨S.val, S.prop, rfl⟩

lemma RM_mul {m a b : ℕ} {f g : Vec m → F₂} (hf : f ∈ RM m a) (hg : g ∈ RM m b) :
    f * g ∈ RM m (a + b) := by
  have h : f * g ∈ RM m a * RM m b := Submodule.mul_mem_mul hf hg
  unfold RM at h
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨u, ⟨S, hS, rfl⟩, v, ⟨S', hS', rfl⟩, rfl⟩
  exact Submodule.subset_span
    ⟨S ∪ S', (Finset.card_union_le _ _).trans (add_le_add hS hS'), monomial_mul S S'⟩

lemma RM_mono {m a b : ℕ} (h : a ≤ b) : RM m a ≤ RM m b := by
  unfold RM
  apply Submodule.span_mono
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans h, rfl⟩

lemma RM_one {m : ℕ} : (1 : Vec m → F₂) ∈ RM m 0 := by
  refine Submodule.subset_span ⟨∅, by simp, ?_⟩
  funext z; simp [monomial]

lemma RM_prod {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Vec m → F₂) (a : ℕ)
    (hf : ∀ i ∈ s, f i ∈ RM m a) : (∏ i ∈ s, f i) ∈ RM m (a * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using RM_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ, add_comm]
    exact RM_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma form_mem {m K n r : ℕ} (d : CodeData m K n) (hW : d.W ≤ RM m r) (c : FormBits K) (u : Vec K) :
    (fun z : Vec m => alternatingForm c u (phi d z)) ∈ RM m r := by
  have h : (fun z : Vec m => alternatingForm c u (phi d z)) =
      ∑ e : Edge K, ((c e * u e.val.1) • (d.basis e.val.2).val +
        (c e * u e.val.2) • (d.basis e.val.1).val) := by
    funext z
    simp only [alternatingForm, phi, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun e _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (hW (d.basis _).prop)) (Submodule.smul_mem _ _ (hW (d.basis _).prop))

lemma edgeAt_planted {m K n : ℕ} (d : CodeData m K n) (c : FormBits K) (π : Equiv.Perm (Fin n))
    (i j : ℕ) (hij : i < j) (hj : j < n) :
    edgeAt (relabel π (formGraph d c)) i j =
      decide (alternatingForm c (evaluations d (π.symm ⟨i, hij.trans hj⟩))
        (evaluations d (π.symm ⟨j, hj⟩)) = 1) := by
  have hi : i < n := hij.trans hj
  have hne : i ≠ j := hij.ne
  unfold edgeAt
  rw [dif_pos hi, dif_pos hj, dif_pos hne]
  have hoe : ∀ h', orderedEdge (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ h' = ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩ := by
    intro h'
    unfold orderedEdge; rw [dif_pos (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij)]
  rw [hoe]
  unfold relabel formGraph
  simp only
  by_cases hab : π.symm ⟨i, hi⟩ < π.symm ⟨j, hj⟩
  · simp only [PLTDet.orderedEdge_val, hab, if_true]
  · simp only [PLTDet.orderedEdge_val, hab, if_false]
    rw [PLTDet.af_symm]

theorem rank_bound {m K n r : ℕ} (d : CodeData m K n) (hW : d.W ≤ RM m r) (a σ : ℚ)
    (c : FormBits K) (π : Equiv.Perm (Fin n)) (y : Graph n)
    (hTN : anchors a n + columns n ≤ n) :
    liftedRank a σ y + (Finset.univ.filter (fun j : Fin (columns n) => ∀ i < anchors a n,
        edgeAt y i (anchors a n + j.val) =
          edgeAt (relabel π (formGraph d c)) i (anchors a n + j.val))).card ≤
      columns n + Fintype.card (Monomials m (r * liftDegree σ n)) := by
  set T := anchors a n with hT
  set N0 := columns n with hN0
  set s := liftDegree σ n with hs
  set J := Finset.univ.filter (fun j : Fin N0 => ∀ i < T,
        edgeAt y i (T + j.val) = edgeAt (relabel π (formGraph d c)) i (T + j.val)) with hJ
  let G : ℕ → Vec m → F₂ := fun i z =>
    if hi : i < n then alternatingForm c (evaluations d (π.symm ⟨i, hi⟩)) (phi d z) else 0
  have hG : ∀ i, G i ∈ RM m r := by
    intro i
    by_cases hi : i < n
    · have : G i = fun z => alternatingForm c (evaluations d (π.symm ⟨i, hi⟩)) (phi d z) := by
        funext z; simp only [G, dif_pos hi]
      rw [this]; exact form_mem d hW _ _
    · have : G i = 0 := by funext z; simp only [G, dif_neg hi, Pi.zero_apply]
      rw [this]; exact Submodule.zero_mem _
  let Λ : Monomials T s → Vec m → F₂ := fun S z => ∏ i ∈ S.val, G i.val z
  have hΛ : ∀ S, Λ S ∈ RM m (r * s) := by
    intro S
    have e1 : Λ S = ∏ i ∈ S.val, G i.val := by
      funext z; simp only [Λ, Finset.prod_apply]
    rw [e1]
    exact RM_mono (Nat.mul_le_mul_left _ S.prop) (RM_prod S.val (fun i => G i.val) r fun i _ => hG _)
  have hclean : ∀ j ∈ J, liftedColumn a σ y j = fun S => Λ S (d.points (π.symm ⟨T + j.val, by
      have := j.2; omega⟩)) := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    funext S
    unfold liftedColumn lift monomial
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := i.2
    have hTj : T + j.val < n := by have := j.2; omega
    show (if edgeAt y i.val (T + j.val) = true then (1 : F₂) else 0) = _
    rw [hj' _ hi, edgeAt_planted _ _ _ _ _ (by omega) hTj, PLTDet.f2_ite_decide]
    simp only [G, dif_pos (show i.val < n by omega)]
    rfl
  choose α hα using fun S => (Submodule.mem_span_range_iff_exists_fun F₂).1
    ((RM_eq m (r * s)) ▸ hΛ S)
  let Φ := Matrix.mulVecLin (Matrix.of fun S (S' : Monomials m (r * s)) => α S S')
  set W := Submodule.span F₂ (Set.range (fun z : Vec m => fun S => Λ S z)) with hW'
  have hWΦ : W ≤ LinearMap.range Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨fun S' => monomial S'.val z, ?_⟩
    funext S
    simp only [Φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← hα S]
    simp [Finset.sum_apply, smul_eq_mul]
  have hdim : Module.finrank F₂ W ≤ Fintype.card (Monomials m (r * s)) := by
    calc Module.finrank F₂ W ≤ Module.finrank F₂ (LinearMap.range Φ) := Submodule.finrank_mono hWΦ
      _ ≤ Module.finrank F₂ (Monomials m (r * s) → F₂) := LinearMap.finrank_range_le _
      _ = _ := Module.finrank_fintype_fun_eq_card F₂
  set col := liftedColumn a σ y with hcol
  have hsplit : Set.range col = (col '' (J : Set (Fin N0))) ∪ ((Jᶜ.image col : Finset _) : Set _) := by
    ext v; simp only [Set.mem_range, Set.mem_union, Set.mem_image, Finset.coe_image,
      Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j ∈ J
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
    · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> exact ⟨j, rfl⟩
  have h1 : Submodule.span F₂ (col '' (J : Set (Fin N0))) ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [hclean j hj, hW']
    apply Submodule.subset_span
    exact ⟨d.points (π.symm ⟨T + j.val, by have := j.2; omega⟩), rfl⟩
  have h2 := finrank_span_finset_le_card (R := F₂) (Jᶜ.image col)
  have h3 : (Jᶜ.image col).card ≤ Jᶜ.card := Finset.card_image_le
  have h4 : Jᶜ.card + J.card = N0 := by
    rw [Finset.card_compl, Fintype.card_fin]; have := Finset.card_le_univ J
    simp only [Fintype.card_fin] at this; omega
  have hrk : liftedRank a σ y ≤ Fintype.card (Monomials m (r * s)) + Jᶜ.card := by
    unfold liftedRank
    rw [← hcol, hsplit, Submodule.span_union]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    exact Nat.add_le_add ((Submodule.finrank_mono h1).trans hdim) (h2.trans h3)
  omega

end PLTL34

open Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

namespace PLTL34
open MaoLowDegree.Counterexample

lemma cheb34 {ι : Type*} (s : Finset ι) (wt f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ wt i)
    (h1 : ∑ i ∈ s, wt i = 1) (μ : ℝ) (hμ : 0 < μ) (hm : ∑ i ∈ s, wt i * f i = μ)
    (h2 : ∑ i ∈ s, wt i * f i ^ 2 ≤ μ + μ ^ 2) :
    ∑ i ∈ s, wt i * (if f i ≤ 3 * μ / 4 then 1 else 0) ≤ 16 / μ := by
  have hpt : ∀ i ∈ s, wt i * (if f i ≤ 3 * μ / 4 then 1 else 0) ≤
      16 / μ ^ 2 * (wt i * (f i - μ) ^ 2) := by
    intro i hi
    split_ifs with hf
    · have h3 : (μ / 4) ^ 2 ≤ (f i - μ) ^ 2 := by nlinarith
      have h4 : 1 ≤ 16 / μ ^ 2 * (f i - μ) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      nlinarith [hw i hi]
    · rw [mul_zero]; exact mul_nonneg (by positivity) (mul_nonneg (hw i hi) (sq_nonneg _))
  have hvar : ∑ i ∈ s, wt i * (f i - μ) ^ 2 ≤ μ := by
    have : ∑ i ∈ s, wt i * (f i - μ) ^ 2 =
        ∑ i ∈ s, wt i * f i ^ 2 - 2 * μ * ∑ i ∈ s, wt i * f i + μ ^ 2 * ∑ i ∈ s, wt i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, hm, h1]; nlinarith
  calc ∑ i ∈ s, wt i * (if f i ≤ 3 * μ / 4 then 1 else 0)
      ≤ ∑ i ∈ s, 16 / μ ^ 2 * (wt i * (f i - μ) ^ 2) := Finset.sum_le_sum hpt
    _ = 16 / μ ^ 2 * ∑ i ∈ s, wt i * (f i - μ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 16 / μ ^ 2 * μ := by gcongr
    _ = 16 / μ := by field_simp

lemma clean_tail34 {α ι : Type*} [Fintype α] [Fintype ι] (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (A : ι → Finset α) (hA : ∀ j j', j ≠ j' → Disjoint (A j) (A j'))
    (hμ : 0 < ∑ j, (1 - ε) ^ (A j).card) :
    ∑ R : Finset α, PLTCheb.w ε R *
        (if (PLTCheb.cnt A R : ℝ) ≤ 3 * (∑ j, (1 - ε) ^ (A j).card) / 4 then 1 else 0)
      ≤ 16 / ∑ j, (1 - ε) ^ (A j).card := by
  set μ := ∑ j, (1 - ε) ^ (A j).card
  apply cheb34 Finset.univ (PLTCheb.w ε) (fun R => (PLTCheb.cnt A R : ℝ))
    (fun R _ => PLTCheb.w_nonneg h0 h1 R) (PLTCheb.sum_w ε) μ hμ
  · simp only [PLTCheb.cnt_cast, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact PLTCheb.sum_w_disj ε (A j)
  · have hq : ∀ j, 0 ≤ (1 - ε) ^ (A j).card := fun j => pow_nonneg (by linarith) _
    have hsq : ∀ R : Finset α, PLTCheb.w ε R * (PLTCheb.cnt A R : ℝ) ^ 2 =
        ∑ j, ∑ j', PLTCheb.w ε R * (if Disjoint (A j ∪ A j') R then 1 else 0) := by
      intro R
      rw [PLTCheb.cnt_cast, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases h1 : Disjoint (A j) R <;> by_cases h2 : Disjoint (A j') R <;>
        simp [h1, h2, Finset.disjoint_union_left]
    simp only [hsq]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := Finset α)]
    simp only [PLTCheb.sum_w_disj]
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

lemma plantedLaw_supp {m K n : ℕ} (d : CodeData m K n) (x : Graph n) (hx : plantedLaw d x ≠ 0) :
    ∃ c π, x = relabel π (formGraph d c) := by
  have : x ∈ (plantedLaw d).support := (PMF.mem_support_iff _ _).2 hx
  unfold plantedLaw at this
  rw [PMF.mem_support_bind_iff] at this
  obtain ⟨c, _, hc⟩ := this
  rw [PMF.support_map] at hc
  obtain ⟨π, _, hπ⟩ := hc
  exact ⟨c, π, hπ.symm⟩

theorem core34 {m K n r : ℕ} (d : CodeData m K n) (hW : d.W ≤ RM m r) (a σ : ℚ) (ε : Rate)
    (hTN : anchors a n + columns n ≤ n)
    (hpos : 0 < cleanMean a ε n)
    (hbin : (Fintype.card (Monomials m (r * liftDegree σ n)) : ℝ) ≤ cleanMean a ε n / 4) :
    1 - 16 / cleanMean a ε n ≤ prob (noise ε (plantedLaw d))
      (fun Y => cleanMean a ε n / 2 ≤ (columns n : ℝ) - (liftedRank a σ Y : ℝ)) := by
  set T := anchors a n with hT
  set N0 := columns n with hN0
  set μ' := cleanMean a ε n with hμ'
  have hμ'e : μ' = (N0 : ℝ) * (1 - ε.val) ^ T := rfl
  have he0 := ε.property.1
  have he1 := ε.property.2
  let A : Fin N0 → Finset (Edge n) := PLTCore.Acol T N0
  set μ := ∑ j, (1 - ε.val) ^ (A j).card with hμdef
  have hμ : μ' ≤ μ := by
    calc μ' = ∑ j : Fin N0, (1 - ε.val) ^ T := by rw [hμ'e]; simp
      _ ≤ μ := Finset.sum_le_sum fun j _ =>
        pow_le_pow_of_le_one (by linarith) (by linarith) (PLTCore.Acol_card_le j)
  have hμpos : 0 < μ := lt_of_lt_of_le hpos hμ
  have htail := clean_tail34 ε.val he0 he1 A (fun j j' h => PLTCore.Acol_disj j j' h) hμpos
  let good : Finset (Edge n) → Prop := fun R => ¬ ((PLTCheb.cnt A R : ℝ) ≤ 3 * μ / 4)
  have hgood : ∀ x, plantedLaw d x ≠ 0 → ∀ R, good R → ∀ y : Graph n,
      (∀ e, e ∉ R → y e = x e) →
        cleanMean a ε n / 2 ≤ (columns n : ℝ) - (liftedRank a σ y : ℝ) := by
    intro x hx R hR y hy
    obtain ⟨c, π, rfl⟩ := plantedLaw_supp _ x hx
    have hrb := rank_bound d hW a σ c π y hTN
    have hle : PLTCheb.cnt A R ≤ (Finset.univ.filter (fun j : Fin N0 => ∀ i < T,
        edgeAt y i (T + j.val) = edgeAt (relabel π (formGraph d c)) i (T + j.val))).card := by
      unfold PLTCheb.cnt
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro i hi
      exact PLTCore.clean_of_disj _ y R j hj hy i hi
    have hR' : 3 * μ / 4 < (PLTCheb.cnt A R : ℝ) := by
      simp only [good, not_le] at hR; exact hR
    have hrb' : (liftedRank a σ y : ℝ) + (PLTCheb.cnt A R : ℝ) ≤
        (N0 : ℝ) + (Fintype.card (Monomials m (r * liftDegree σ n)) : ℝ) := by
      exact_mod_cast (Nat.add_le_add_left hle _).trans hrb
    linarith
  have hlow := PLTNoise.noise_lower ε (plantedLaw d)
    (fun Y => cleanMean a ε n / 2 ≤ (columns n : ℝ) - (liftedRank a σ Y : ℝ)) good hgood
  have hsplit : ∑ R ∈ Finset.univ.filter good, PLTNoise.wR ε R =
      1 - ∑ R : Finset (Edge n), PLTCheb.w ε.val R *
        (if (PLTCheb.cnt A R : ℝ) ≤ 3 * μ / 4 then 1 else 0) := by
    have h1 := PLTCheb.sum_w (α := Edge n) ε.val
    have hh : (1 : ℝ) - ∑ R : Finset (Edge n), PLTCheb.w ε.val R *
        (if (PLTCheb.cnt A R : ℝ) ≤ 3 * μ / 4 then 1 else 0) = ∑ R : Finset (Edge n),
        (PLTCheb.w ε.val R - PLTCheb.w ε.val R *
        (if (PLTCheb.cnt A R : ℝ) ≤ 3 * μ / 4 then 1 else 0)) := by
      rw [Finset.sum_sub_distrib, h1]
    rw [Finset.sum_filter, hh]
    refine Finset.sum_congr rfl fun R _ => ?_
    unfold PLTNoise.wR PLTCheb.w
    by_cases hc : (PLTCheb.cnt A R : ℝ) ≤ 3 * μ / 4
    · have hg : ¬ good R := fun h => h hc
      rw [if_neg hg, if_pos hc]; ring
    · have hg : good R := hc
      rw [if_pos hg, if_neg hc]; ring
  have hS : 1 - 16 / μ' ≤ ∑ R ∈ Finset.univ.filter good, PLTNoise.wR ε R := by
    rw [hsplit]
    have : 16 / μ ≤ 16 / μ' := div_le_div_of_nonneg_left (by norm_num) hpos hμ
    linarith
  have key := (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PLTCore.probE_le_one _ _))).1 hlow
  unfold prob
  refine le_trans hS (le_trans (le_of_eq ?_) key)
  congr

end PLTL34

open Classical Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

namespace PLTL34N
open MaoLowDegree.Counterexample

lemma card_mon (m k : ℕ) (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) (hk : k ≤ m) :
    (Fintype.card (Monomials m k) : ℝ) * (ρ ^ k * (1 - ρ) ^ (m - k)) ≤ 1 := by
  rw [Fintype.card_subtype]
  have hsum := Finset.sum_pow_mul_eq_add_pow ρ (1 - ρ) (Finset.univ : Finset (Fin m))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, add_sub_cancel, one_pow] at hsum
  have hρ1 : ρ ≤ 1 - ρ := by linarith
  have e : ((Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ k).card : ℝ) *
      (ρ ^ k * (1 - ρ) ^ (m - k)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ k), ρ ^ k * (1 - ρ) ^ (m - k) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [e]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ k), ρ ^ k * (1 - ρ) ^ (m - k)
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ k),
          ρ ^ S.card * (1 - ρ) ^ (m - S.card) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS' := (Finset.mem_filter.1 hS).2
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hS'
        have hm : m - S.card = u + (m - k) := by omega
        rw [hm, hu, pow_add, pow_add, mul_assoc]
        have : (0 : ℝ) ≤ 1 - ρ := by linarith
        gcongr
    _ ≤ ∑ S : Finset (Fin m), ρ ^ S.card * (1 - ρ) ^ (m - S.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun S _ _ => mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (by linarith) _)
    _ = 1 := hsum

lemma ell_le (n : ℕ) (hn : 1 ≤ n) : (ell n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  have h0 : 0 ≤ Real.log n / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_nonneg (by norm_num))
  have := Nat.ceil_lt_add_one h0
  unfold ell log₂; linarith

lemma N1 (a : ℚ) (ha : 0 < a) (ε : Rate) (hε : ε.val < 1) (n : ℕ) (hn : 4 ≤ n) :
    Real.exp ((1 / 2 - a * noiseExponent ε) * Real.log n -
      (Real.log 2 + a * (-Real.log (1 - ε.val)))) ≤ cleanMean a ε n := by
  set L := Real.log n with hL
  set l2 := Real.log 2 with hl2d
  have hl2 : 0 < l2 := Real.log_pos (by norm_num)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set lam := -Real.log (1 - ε.val) with hlam
  have h1e : 0 < 1 - ε.val := by linarith
  have hlam0 : 0 ≤ lam := by
    rw [hlam, neg_nonneg]; exact Real.log_nonpos h1e.le (by linarith [ε.property.1])
  have hne : noiseExponent ε = lam / l2 := by unfold noiseExponent log₂; rw [hlam]; ring
  have hℓ := ell_le n (by omega)
  have hT : (anchors a n : ℝ) ≤ a * ell n := Nat.floor_le (mul_nonneg ha'.le (Nat.cast_nonneg _))
  have hpow : Real.exp (-(a * (L / l2 + 1) * lam)) ≤ (1 - ε.val) ^ anchors a n := by
    have e : (1 - ε.val) ^ anchors a n = Real.exp (anchors a n * Real.log (1 - ε.val)) := by
      rw [Real.exp_nat_mul, Real.exp_log h1e]
    rw [e, Real.exp_le_exp]
    have h3 : (anchors a n : ℝ) * lam ≤ a * (L / l2 + 1) * lam := by
      apply mul_le_mul_of_nonneg_right _ hlam0
      calc (anchors a n : ℝ) ≤ a * ell n := hT
        _ ≤ a * (L / l2 + 1) := mul_le_mul_of_nonneg_left hℓ ha'.le
    have h4 : Real.log (1 - ε.val) = -lam := by rw [hlam]; ring
    rw [h4]; linarith
  have hN0 : Real.exp (L / 2 - l2) ≤ (columns n : ℝ) := by
    have hs := @Real.real_sqrt_lt_nat_sqrt_succ n
    have hsq : Real.sqrt n = Real.exp (L / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), ← hL]; ring_nf
    have h2 : (2 : ℝ) ≤ Real.sqrt n := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have h5 : Real.exp (L / 2 - l2) = Real.sqrt n / 2 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), hsq]
    unfold columns
    rw [h5]; linarith
  unfold cleanMean
  calc Real.exp ((1 / 2 - a * noiseExponent ε) * L - (l2 + a * lam))
      = Real.exp (L / 2 - l2) * Real.exp (-(a * (L / l2 + 1) * lam)) := by
        rw [← Real.exp_add, hne]; congr 1; field_simp; ring
    _ ≤ _ := mul_le_mul hN0 hpow (Real.exp_pos _).le (by positivity)

lemma be_nonneg (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) : 0 ≤ binaryEntropy ρ := by
  unfold binaryEntropy log₂
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a1 : Real.log ρ ≤ 0 := Real.log_nonpos h0.le h1.le
  have a2 : Real.log (1 - ρ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have : 0 ≤ -ρ * (Real.log ρ / Real.log 2) := by
    rw [neg_mul, neg_nonneg]; exact mul_nonpos_of_nonneg_of_nonpos h0.le (div_nonpos_of_nonpos_of_nonneg a1 hl2.le)
  have : 0 ≤ (1 - ρ) * (Real.log (1 - ρ) / Real.log 2) * (-1) := by
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 1 - ρ by linarith)
      (div_nonpos_of_nonpos_of_nonneg a2 hl2.le)
    linarith
  linarith

lemma N2 (r : ℕ) (b : ℝ) (hb : 1 < b) (σ : ℚ) (hσ : 0 < σ) (hρ0 : 0 < (r : ℝ) * σ / b)
    (hρ : (r : ℝ) * σ / b < 1 / 2) (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (Monomials (ambientDimension b n) (r * liftDegree σ n)) : ℝ) ≤
      Real.exp (b * binaryEntropy ((r : ℝ) * σ / b) * Real.log n +
        (b + 1) * binaryEntropy ((r : ℝ) * σ / b) * Real.log 2) := by
  set ρ := (r : ℝ) * σ / b with hρd
  set L := Real.log n
  set l2 := Real.log 2 with hl2d
  have hl2 : 0 < l2 := Real.log_pos (by norm_num)
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hb0 : 0 < b := by linarith
  set ℓ := (ell n : ℝ) with hℓd
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have hℓ := ell_le n hn
  set m := ambientDimension b n with hmd
  set k := r * liftDegree σ n with hkd
  have hm1 : b * ℓ ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : (m : ℝ) < b * ℓ + 1 := Nat.ceil_lt_add_one (mul_nonneg hb0.le hℓ0)
  have hs : (liftDegree σ n : ℝ) ≤ σ * ℓ := Nat.floor_le (mul_nonneg hσ'.le hℓ0)
  have hkρ : (k : ℝ) ≤ ρ * m := by
    have : (k : ℝ) = r * (liftDegree σ n : ℝ) := by rw [hkd]; push_cast; ring
    rw [this]
    calc (r : ℝ) * liftDegree σ n ≤ r * (σ * ℓ) := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = ρ * (b * ℓ) := by rw [hρd]; field_simp
      _ ≤ ρ * m := mul_le_mul_of_nonneg_left hm1 hρ0.le
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := hkρ.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact_mod_cast this
  have hc := card_mon m k ρ hρ0 hρ.le hkm
  have h1ρ : 0 < 1 - ρ := by linarith
  have eP : ρ ^ k * (1 - ρ) ^ (m - k) =
      Real.exp (k * Real.log ρ + ((m : ℝ) - k) * Real.log (1 - ρ)) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hρ0, ← Nat.cast_sub hkm, Real.exp_nat_mul,
      Real.exp_log h1ρ]
  rw [eP] at hc
  have hcard : (Fintype.card (Monomials m k) : ℝ) ≤
      Real.exp (-(k * Real.log ρ + ((m : ℝ) - k) * Real.log (1 - ρ))) := by
    set X := k * Real.log ρ + ((m : ℝ) - k) * Real.log (1 - ρ)
    calc (Fintype.card (Monomials m k) : ℝ)
        = (Fintype.card (Monomials m k) : ℝ) * Real.exp X * Real.exp (-X) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (-X) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = Real.exp (-X) := one_mul _
  have hH : -ρ * Real.log ρ - (1 - ρ) * Real.log (1 - ρ) = binaryEntropy ρ * l2 := by
    unfold binaryEntropy log₂; rw [hl2d]; field_simp
  have hbe := be_nonneg ρ hρ0 (by linarith)
  have hdiff : 0 ≤ Real.log (1 - ρ) - Real.log ρ := by
    have := Real.log_le_log hρ0 (show ρ ≤ 1 - ρ by linarith); linarith
  have hexp : -(k * Real.log ρ + ((m : ℝ) - k) * Real.log (1 - ρ)) ≤
      b * binaryEntropy ρ * L + (b + 1) * binaryEntropy ρ * l2 := by
    have e1 : -(k * Real.log ρ + ((m : ℝ) - k) * Real.log (1 - ρ)) =
        -(m : ℝ) * Real.log (1 - ρ) + k * (Real.log (1 - ρ) - Real.log ρ) := by ring
    have e2 : (k : ℝ) * (Real.log (1 - ρ) - Real.log ρ) ≤
        ρ * m * (Real.log (1 - ρ) - Real.log ρ) := mul_le_mul_of_nonneg_right hkρ hdiff
    have e3 : -(m : ℝ) * Real.log (1 - ρ) + ρ * m * (Real.log (1 - ρ) - Real.log ρ) =
        m * (binaryEntropy ρ * l2) := by rw [← hH]; ring
    have hHn : 0 ≤ binaryEntropy ρ * l2 := mul_nonneg hbe hl2.le
    have e4 : (m : ℝ) * (binaryEntropy ρ * l2) ≤ (b * ℓ + 1) * (binaryEntropy ρ * l2) :=
      mul_le_mul_of_nonneg_right hm2.le hHn
    have e5 : (b * ℓ + 1) * (binaryEntropy ρ * l2) ≤
        (b * (L / l2 + 1) + 1) * (binaryEntropy ρ * l2) := by
      apply mul_le_mul_of_nonneg_right _ hHn
      nlinarith
    have e6 : (b * (L / l2 + 1) + 1) * (binaryEntropy ρ * l2) =
        b * binaryEntropy ρ * L + (b + 1) * binaryEntropy ρ * l2 := by
      field_simp; ring
    linarith
  exact hcard.trans (Real.exp_le_exp.2 hexp)

lemma prob_le_one {α : Type} [Fintype α] (p : PMF α) (E : α → Prop) : prob p E ≤ 1 := by
  unfold prob
  have := PLTCore.probE_le_one p E
  have h := ENNReal.toReal_mono ENNReal.one_ne_top this
  simpa using h

end PLTL34N

open MaoLowDegree.Counterexample in
theorem solution (r : ℕ) (β₁ β₂ b κ : ℝ)
    (hparams : Admissible r β₁ β₂ b κ) (C : Construction r b κ)
    (hC : ValidConstruction β₁ C) (a σ : ℚ) (ha : 0 < a) (hσ : 0 < σ)
    (ε : Rate) (hε : ε.val < 1) (hrank : PlantedConditions r b a σ ε) :
    Tendsto (fun n => prob (noise ε (constructedFamily C n))
      (fun Y => cleanMean a ε n / 2 ≤ (columns n : ℝ) - (liftedRank a σ Y : ℝ)))
      atTop (nhds 1) := by
  obtain ⟨hr3, -, -, hbmax, -, -⟩ := hparams
  have hb1 : 1 < b := lt_of_le_of_lt (le_max_left _ _) hbmax
  have hb0 : 0 < b := by linarith
  obtain ⟨hρ, hgap⟩ := hrank
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hρ0 : 0 < (r : ℝ) * σ / b := by
    have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    positivity
  set be := binaryEntropy ((r : ℝ) * σ / b) with hbed
  have hbe0 : 0 ≤ be := PLTL34N.be_nonneg _ hρ0 (by linarith)
  set γ := 1 / 2 - a * noiseExponent ε with hγ
  set β := b * be with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hb0.le hbe0
  have hγβ : β < γ := hgap
  have hγ0 : 0 < γ := lt_of_le_of_lt hβ0 hγβ
  set l2 := Real.log 2 with hl2d
  have hl2 : 0 < l2 := Real.log_pos (by norm_num)
  set c₁ := l2 + a * (-Real.log (1 - ε.val)) with hc₁
  set c₂ := (b + 1) * be * l2 with hc₂
  have hlow : Tendsto (fun n : ℕ => 1 - 16 / Real.exp (γ * Real.log n - c₁)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => γ * Real.log n - c₁) atTop atTop := by
      apply tendsto_atTop_add_const_right
      exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hγ0
    have h2 := Real.tendsto_exp_atTop.comp h1
    have h3 : Tendsto (fun n : ℕ => 16 / Real.exp (γ * Real.log n - c₁)) atTop (nhds 0) :=
      Tendsto.div_atTop tendsto_const_nhds h2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  set U : ℝ := 2 * a / l2 + a + 2 with hU
  have hU0 : 0 ≤ U := by positivity
  have hL : ∀ᶠ n : ℕ in atTop, (c₁ + c₂ + Real.log 4) / (γ - β) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hn1 : ∀ᶠ n : ℕ in atTop, U ^ 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hn2 : ∀ᶠ n : ℕ in atTop, max C.n₀ 4 ≤ n := eventually_ge_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [hL, hn1, hn2] with n hLn hUn hn
    have hn0 : C.n₀ ≤ n := le_of_max_le_left hn
    have hn4 : 4 ≤ n := le_of_max_le_right hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hTN : anchors a n + columns n ≤ n := by
      set u := Real.sqrt n with hu
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have huU : U ≤ u := by
        rw [hu]; exact Real.le_sqrt_of_sq_le hUn
      have hun : u ^ 2 = n := Real.sq_sqrt (by positivity)
      have hlog : Real.log n ≤ 2 * u := by
        have := Real.log_le_rpow_div (x := (n : ℝ)) (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [← Real.sqrt_eq_rpow] at this
        linarith
      have hT : (anchors a n : ℝ) ≤ a * (2 * u / l2 + 1) := by
        have h1 : (anchors a n : ℝ) ≤ a * ell n :=
          Nat.floor_le (mul_nonneg ha'.le (Nat.cast_nonneg _))
        have h2 := PLTL34N.ell_le n (by omega)
        have h3 : Real.log n / l2 ≤ 2 * u / l2 := div_le_div_of_nonneg_right hlog hl2.le
        calc (anchors a n : ℝ) ≤ a * ell n := h1
          _ ≤ a * (2 * u / l2 + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'.le
      have hN : (columns n : ℝ) ≤ u := Real.nat_sqrt_le_real_sqrt
      have key : a * (2 * u / l2 + 1) + u ≤ u ^ 2 := by
        have e : a * (2 * u / l2 + 1) = (2 * a / l2) * u + a := by field_simp
        rw [e]
        have h1 : (2 * a / l2 + a + 2) * u ≤ u * u := mul_le_mul_of_nonneg_right huU hu0
        have h2 : 1 ≤ u := by
          have : (2 : ℝ) ≤ U := by rw [hU]; have : 0 ≤ 2 * a / l2 := by positivity
                                   linarith
          linarith
        nlinarith
      have : ((anchors a n + columns n : ℕ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    have hN1 := PLTL34N.N1 a ha ε hε n hn4
    have hN2 := PLTL34N.N2 r b hb1 σ hσ hρ0 hρ n (by omega)
    have hcm : Real.exp (γ * Real.log n - c₁) ≤ cleanMean a ε n := hN1
    have hpos : 0 < cleanMean a ε n := lt_of_lt_of_le (Real.exp_pos _) hcm
    have hbin : (Fintype.card (Monomials (ambientDimension b n) (r * liftDegree σ n)) : ℝ) ≤
        cleanMean a ε n / 4 := by
      have e1 : Real.exp (β * Real.log n + c₂) * 4 ≤ Real.exp (γ * Real.log n - c₁) := by
        rw [show (4 : ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)], ← Real.exp_add,
          Real.exp_le_exp]
        have hgβ : 0 < γ - β := by linarith
        have := (div_le_iff₀ hgβ).1 hLn
        nlinarith
      have e2 : Real.exp (b * be * Real.log n + (b + 1) * be * l2) = Real.exp (β * Real.log n + c₂) := rfl
      rw [le_div_iff₀ (by norm_num)]
      calc _ ≤ Real.exp (β * Real.log n + c₂) * 4 := by
            rw [← e2]; exact mul_le_mul_of_nonneg_right hN2 (by norm_num)
        _ ≤ _ := e1.trans hcm
    have hcore := PLTL34.core34 (C.data n hn0) (hC.2 n hn0).2.1 a σ ε hTN hpos hbin
    unfold constructedFamily
    rw [dif_pos hn0]
    have : 16 / cleanMean a ε n ≤ 16 / Real.exp (γ * Real.log n - c₁) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hcm
    linarith
  · exact Eventually.of_forall fun n => PLTL34N.prob_le_one _ _

