-- Prove2me | solution 1 for StationaryBipMatching.slot_disc_bound_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:54:40.462489+00:00
-- url     : https://prove2.me/submissions/eca2c26f-7358-465d-b6f8-5549c36fbaf5

import Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot

section T3Bpart0

open MeasureTheory Finset
open scoped Classical

namespace StationaryBipMatching
namespace T3B

variable {m k : ℕ}


noncomputable def flipOp (p q : ℝ) (φ : Bool → ℝ) (b : Bool) : ℝ :=
  ∑ b', flipProb p q b b' * φ b'


noncomputable def prodFn {L : ℕ} (φ : Fin m → Fin L → Bool → ℝ) (x : Fin m → Fin L → Bool) : ℝ :=
  ∏ i, ∏ l, φ i l (x i l)

lemma topStep_prodFn (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ)
    (h : ℝ) (φ : Fin m → Fin L → Bool → ℝ) :
    topStep lam mu gam E L h (prodFn φ) =
      prodFn (fun i l => flipOp (h * lam i / (2 * L)) (h * cmpNu mu gam E i) (φ i l)) := by
  funext x
  simp only [topStep, topKernel, prodFn, flipOp]
  have hi : ∀ i, ∏ l, ∑ b', flipProb (h * lam i / (2 * L)) (h * cmpNu mu gam E i) (x i l) b' *
      φ i l b' = ∑ y : Fin L → Bool, ∏ l, flipProb (h * lam i / (2 * L))
        (h * cmpNu mu gam E i) (x i l) (y l) * φ i l (y l) := fun i => Fintype.prod_sum _
  simp_rw [hi]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma topStep_iter_prodFn (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (L : ℕ) (h : ℝ) (n : ℕ) (φ : Fin m → Fin L → Bool → ℝ) :
    (topStep lam mu gam E L h)^[n] (prodFn φ) =
      prodFn (fun i l => (flipOp (h * lam i / (2 * L)) (h * cmpNu mu gam E i))^[n] (φ i l)) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, topStep_prodFn, ih]
    rfl


noncomputable def teφ (E : Fin m → Fin k → Prop) (j : Fin k) {L : ℕ} (i : Fin m) (_l : Fin L)
    (b : Bool) : ℝ :=
  if E i j ∧ b = true then 0 else 1

lemma slotCount_eq_zero {L : ℕ} (x : Fin m → Fin L → Bool) (i : Fin m) :
    slotCount x i = 0 ↔ ∀ l, x i l = false := by
  simp [slotCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

lemma cmpTE_eq_prodFn (E : Fin m → Fin k → Prop) (j : Fin k) {L : ℕ} (x : Fin m → Fin L → Bool) :
    cmpTE E (slotCount x) j = prodFn (teφ E j) x := by
  unfold cmpTE prodFn
  split_ifs with H
  · symm
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun l _ => ?_
    unfold teφ
    by_cases hij : E i j
    · have := (slotCount_eq_zero x i).1 (H i hij) l
      simp [this]
    · simp [hij]
  · symm
    push Not at H
    obtain ⟨i, hij, hc⟩ := H
    have : ∃ l, x i l = true := by
      by_contra hne
      push Not at hne
      exact hc ((slotCount_eq_zero x i).2 fun l => by simpa using hne l)
    obtain ⟨l, hl⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ l) ?_)
    simp [teφ, hij, hl]




def off1 (b : Bool) : ℝ := if b then 0 else 1

lemma flipOp_false (p q : ℝ) (φ : Bool → ℝ) :
    flipOp p q φ false = (1 - p) * φ false + p * φ true := by
  simp [flipOp, flipProb]; ring

lemma flipOp_true (p q : ℝ) (φ : Bool → ℝ) :
    flipOp p q φ true = q * φ false + (1 - q) * φ true := by
  simp [flipOp, flipProb]; ring

lemma flipOp_one (p q : ℝ) : flipOp p q (fun _ => 1) = fun _ => 1 := by
  funext b; cases b
  · rw [flipOp_false]; ring
  · rw [flipOp_true]; ring

lemma flipOp_iter_one (p q : ℝ) (n : ℕ) : (flipOp p q)^[n] (fun _ => 1) = fun _ => 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, flipOp_one, ih]

lemma flipOp_smul (p q c : ℝ) (φ : Bool → ℝ) :
    flipOp p q (fun b => c * φ b) = fun b => c * flipOp p q φ b := by
  funext b; simp only [flipOp, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; ring

lemma flipOp_iter_smul (p q c : ℝ) (n : ℕ) (φ : Bool → ℝ) :
    (flipOp p q)^[n] (fun b => c * φ b) = fun b => c * (flipOp p q)^[n] φ b := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, flipOp_smul, ih, Function.iterate_succ_apply]


noncomputable def fseq (p q : ℝ) (n : ℕ) : ℝ := (flipOp p q)^[n] off1 false

noncomputable def gseq (p q : ℝ) (n : ℕ) : ℝ := (flipOp p q)^[n] off1 true

lemma fg_closed (p q : ℝ) (hpq : p + q ≠ 0) (n : ℕ) :
    fseq p q n = 1 - p / (p + q) * (1 - (1 - p - q) ^ n) ∧
      gseq p q n = (1 - p / (p + q)) * (1 - (1 - p - q) ^ n) := by
  induction n with
  | zero => simp [fseq, gseq, off1]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have ef : fseq p q (n + 1) = (1 - p) * fseq p q n + p * gseq p q n := by
      simp only [fseq, gseq, Function.iterate_succ_apply', flipOp_false]
    have eg : gseq p q (n + 1) = q * fseq p q n + (1 - q) * gseq p q n := by
      simp only [fseq, gseq, Function.iterate_succ_apply', flipOp_true]
    rw [ef, eg, h1, h2]
    constructor <;> field_simp <;> ring


lemma fseq_add (p q : ℝ) (hpq : p + q ≠ 0) (a b : ℕ) :
    fseq p q (a + b) = fseq p q a * fseq p q b + (1 - fseq p q a) * gseq p q b := by
  rw [(fg_closed p q hpq _).1, (fg_closed p q hpq _).1, (fg_closed p q hpq _).1,
    (fg_closed p q hpq _).2, pow_add]
  field_simp
  ring

lemma fg_bounds (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hpq1 : p + q ≤ 1) (n : ℕ) :
    0 ≤ fseq p q n ∧ fseq p q n ≤ 1 ∧ 0 ≤ gseq p q n ∧ gseq p q n ≤ 1 := by
  have hpq : p + q ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := fg_closed p q hpq n
  have hθ0 : 0 ≤ 1 - p - q := by linarith
  have hθ1 : 1 - p - q ≤ 1 := by linarith
  have hu0 : 0 ≤ 1 - (1 - p - q) ^ n := sub_nonneg.2 (pow_le_one₀ hθ0 hθ1)
  have hu1 : 1 - (1 - p - q) ^ n ≤ 1 := by have := pow_nonneg hθ0 n; linarith
  have hπ0 : 0 ≤ p / (p + q) := by positivity
  have hπ1 : p / (p + q) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith


lemma flipOp_iter_off1 (p q : ℝ) (n : ℕ) :
    (flipOp p q)^[n] off1 = fun b => if b then gseq p q n else fseq p q n := by
  funext b; cases b <;> rfl


lemma one_sub_pow_le_exp (x : ℝ) (hx : x ≤ 1) (L : ℕ) :
    (1 - x) ^ L ≤ Real.exp (-(L * x)) := by
  have h0 : 0 ≤ 1 - x := by linarith
  calc (1 - x) ^ L ≤ (Real.exp (-x)) ^ L := pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg x) L
    _ = Real.exp (-(L * x)) := by rw [← Real.exp_nat_mul]; ring_nf




section TopFormulas
variable (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ) (h : ℝ)


noncomputable def pI (i : Fin m) : ℝ := h * lam i / (2 * L)

noncomputable def rI (i : Fin m) : ℝ := h * cmpNu mu gam E i

noncomputable def fI (i : Fin m) (n : ℕ) : ℝ := fseq (pI lam L h i) (rI mu gam E h i) n

noncomputable def gI (i : Fin m) (n : ℕ) : ℝ := gseq (pI lam L h i) (rI mu gam E h i) n

lemma teφ_eq (j : Fin k) (i : Fin m) (l : Fin L) :
    (teφ E j i l : Bool → ℝ) = if E i j then off1 else fun _ => 1 := by
  funext b; by_cases hij : E i j <;> cases b <;> simp [teφ, off1, hij]

lemma TE_fun_eq (j : Fin k) :
    (fun x : Fin m → Fin L → Bool => cmpTE E (slotCount x) j) = prodFn (teφ E j) := by
  funext x; exact cmpTE_eq_prodFn E j x

lemma TN_eq (j : Fin k) (N : ℕ) :
    ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j)) (fun _ _ => false) =
      ∏ i ∈ Finset.univ.filter (fun i => E i j), (fI lam mu gam E L h i N) ^ L := by
  rw [TE_fun_eq, topStep_iter_prodFn]
  simp only [prodFn]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : ∀ l : Fin L, ((flipOp (h * lam i / (2 * L)) (h * cmpNu mu gam E i))^[N] (teφ E j i l))
      false = if E i j then fI lam mu gam E L h i N else 1 := by
    intro l
    rw [teφ_eq]
    by_cases hij : E i j
    · simp only [hij, if_true]; rfl
    · simp only [hij, if_false, flipOp_iter_one]
  simp_rw [this]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> simp


noncomputable def t2fac (j kk : Fin k) (N n : ℕ) (i : Fin m) : ℝ :=
  if E i kk ∧ E i j then fI lam mu gam E L h i n * fI lam mu gam E L h i (N - n)
  else if E i kk then fI lam mu gam E L h i n
  else if E i j then fI lam mu gam E L h i N else 1

lemma T2_eq (j kk : Fin k) (N n : ℕ) (hn : n ≤ N) :
    ((topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
      ((topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j)) x))
        (fun _ _ => false) = ∏ i, (t2fac lam mu gam E L h j kk N n i) ^ L := by
  rw [TE_fun_eq, topStep_iter_prodFn]
  have hmul : (fun x : Fin m → Fin L → Bool => cmpTE E (slotCount x) kk *
      prodFn (fun i l => (flipOp (h * lam i / (2 * L)) (h * cmpNu mu gam E i))^[N - n]
        (teφ E j i l)) x) =
      prodFn (fun i l b => teφ E kk i l b *
        (flipOp (h * lam i / (2 * L)) (h * cmpNu mu gam E i))^[N - n] (teφ E j i l) b) := by
    funext x
    rw [cmpTE_eq_prodFn]
    simp only [prodFn, ← Finset.prod_mul_distrib]
  rw [hmul, topStep_iter_prodFn]
  simp only [prodFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  set p := h * lam i / (2 * L)
  set q := h * cmpNu mu gam E i
  have hfac : ∀ l : Fin L, ((flipOp p q)^[n] fun b => teφ E kk i l b *
      (flipOp p q)^[N - n] (teφ E j i l) b) false = t2fac lam mu gam E L h j kk N n i := by
    intro l
    simp only [t2fac, fI]
    by_cases hk : E i kk <;> by_cases hj : E i j
    · have e : (fun b => teφ E kk i l b * (flipOp p q)^[N - n] (teφ E j i l) b) =
          fun b => fseq p q (N - n) * off1 b := by
        funext b; rw [teφ_eq, teφ_eq]; simp only [hk, hj, if_true, flipOp_iter_off1]
        cases b <;> simp [off1]
      rw [e, flipOp_iter_smul]
      simp only [hk, hj, and_self, if_true]
      show fseq p q (N - n) * fseq p q n = _
      rw [mul_comm]; rfl
    · have e : (fun b => teφ E kk i l b * (flipOp p q)^[N - n] (teφ E j i l) b) = off1 := by
        funext b; rw [teφ_eq, teφ_eq]
        simp only [hk, hj, if_true, if_false, flipOp_iter_one, mul_one]
      rw [e]
      simp only [hk, hj, and_false, if_true, if_false]
      rfl
    · have e : (fun b => teφ E kk i l b * (flipOp p q)^[N - n] (teφ E j i l) b) =
          (flipOp p q)^[N - n] off1 := by
        funext b; rw [teφ_eq, teφ_eq]; simp only [hk, hj, if_true, if_false, one_mul]
      rw [e, ← Function.iterate_add_apply, Nat.add_sub_cancel' hn]
      simp only [hk, hj, false_and, if_true, if_false]
      rfl
    · have e : (fun b => teφ E kk i l b * (flipOp p q)^[N - n] (teφ E j i l) b) = fun _ => 1 := by
        funext b; rw [teφ_eq, teφ_eq]; simp only [hk, hj, if_false, flipOp_iter_one, mul_one]
      rw [e, flipOp_iter_one]
      simp [hk, hj]
  rw [Finset.prod_congr rfl (fun l _ => hfac l), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]


noncomputable def t2dec (j kk : Fin k) (N n : ℕ) (i : Fin m) : ℝ :=
  if E i kk ∧ E i j then (1 - fI lam mu gam E L h i n) * gI lam mu gam E L h i (N - n)
  else if E i kk then 1 - fI lam mu gam E L h i n else 0

lemma T2_le (j kk : Fin k) (N n : ℕ) (hn : n ≤ N)
    (hpr : ∀ i, 0 < pI lam L h i ∧ 0 ≤ rI mu gam E h i ∧ pI lam L h i + rI mu gam E h i ≤ 1) :
    ((topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
      ((topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j)) x))
        (fun _ _ => false) ≤
      ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j)) (fun _ _ => false) *
        Real.exp (-(∑ i, (L : ℝ) * t2dec lam mu gam E L h j kk N n i)) := by
  rw [T2_eq lam mu gam E L h j kk N n hn, TN_eq, Finset.prod_filter, Real.exp_neg,
    Real.exp_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · obtain ⟨hp, hr, h1⟩ := hpr i
    have b1 := fg_bounds _ _ hp hr h1 n
    have b2 := fg_bounds _ _ hp hr h1 (N - n)
    have b3 := fg_bounds _ _ hp hr h1 N
    unfold t2fac fI
    split_ifs
    · exact pow_nonneg (mul_nonneg b1.1 b2.1) _
    · exact pow_nonneg b1.1 _
    · exact pow_nonneg b3.1 _
    · simp
  · obtain ⟨hp, hr, h1⟩ := hpr i
    have hpq : pI lam L h i + rI mu gam E h i ≠ 0 := by linarith
    have b1 := fg_bounds _ _ hp hr h1 n
    have b2 := fg_bounds _ _ hp hr h1 (N - n)
    have b3 := fg_bounds _ _ hp hr h1 N
    have gb := fg_bounds _ _ hp hr h1 (N - n)
    have ck := fseq_add _ _ hpq n (N - n)
    rw [Nat.add_sub_cancel' hn] at ck
    rw [← Real.exp_neg]
    unfold t2fac t2dec
    simp only [fI, gI] at *
    set f := fseq (pI lam L h i) (rI mu gam E h i)
    set g := gseq (pI lam L h i) (rI mu gam E h i)
    by_cases hk : E i kk <;> by_cases hj : E i j
    · simp only [hk, hj, and_self, if_true]
      have hd0 : 0 ≤ (1 - f n) * g (N - n) := mul_nonneg (by linarith) gb.2.2.1
      have hd1 : (1 - f n) * g (N - n) ≤ 1 := by nlinarith
      have key : f n * f (N - n) ≤ f N * (1 - (1 - f n) * g (N - n)) := by nlinarith
      calc (f n * f (N - n)) ^ L ≤ (f N * (1 - (1 - f n) * g (N - n))) ^ L :=
            pow_le_pow_left₀ (mul_nonneg b1.1 b2.1) key L
        _ = f N ^ L * (1 - (1 - f n) * g (N - n)) ^ L := mul_pow _ _ _
        _ ≤ f N ^ L * Real.exp (-(L * ((1 - f n) * g (N - n)))) :=
            mul_le_mul_of_nonneg_left (one_sub_pow_le_exp _ hd1 L) (pow_nonneg b3.1 _)
    · simp only [hk, hj, and_false, if_true, if_false, one_mul]
      have := one_sub_pow_le_exp (1 - f n) (by linarith) L
      simpa using this
    · simp only [hk, hj, false_and, if_true, if_false, mul_zero, neg_zero, Real.exp_zero,
        mul_one]
      exact le_refl _
    · simp [hk, hj]
end TopFormulas

end T3B
end StationaryBipMatching

end T3Bpart0

section T3Bpart1

open MeasureTheory Finset Set

namespace StationaryBipMatching
namespace T3B

lemma exp_neg_div_le (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) :
    Real.exp (-(p / r)) ≤ r / (p + r) := by
  have h1 : 1 + p / r ≤ Real.exp (p / r) := by linarith [Real.add_one_le_exp (p / r)]
  have hpos : 0 < 1 + p / r := by positivity
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (r / (p + r))⁻¹ = 1 + p / r := by field_simp; ring
    _ ≤ _ := h1

lemma pow_ge_exp (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    Real.exp (-(n * x)) * (1 - n * x ^ 2) ≤ (1 - x) ^ n := by
  have h1 : Real.exp (-x) * (1 - x ^ 2) ≤ 1 - x := by
    have := Real.add_one_le_exp x
    have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have hp := Real.exp_pos (-x)
    nlinarith
  have h2 : 0 ≤ Real.exp (-x) * (1 - x ^ 2) := by
    apply mul_nonneg (Real.exp_pos _).le; nlinarith
  have hb : 1 + n * (-(x ^ 2)) ≤ (1 + -(x ^ 2)) ^ n := one_add_mul_le_pow (by nlinarith) n
  calc Real.exp (-(n * x)) * (1 - n * x ^ 2) ≤ Real.exp (-(n * x)) * (1 - x ^ 2) ^ n := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have : 1 + n * (-(x ^ 2)) = 1 - n * x ^ 2 := by ring
        rw [← this]; simpa [sub_eq_add_neg] using hb
    _ = (Real.exp (-x) * (1 - x ^ 2)) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    _ ≤ (1 - x) ^ n := pow_le_pow_left₀ h2 h1 n

lemma F_integrableOn (ν a : ℝ) (hν : 0 < ν) (q : ℝ → ℝ) (hqc : Continuous q)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    IntegrableOn (fun v => Real.exp (-(ν * v)) * q v) (Ioi a) := by
  have hi := exp_neg_integrableOn_Ioi a hν
  refine hi.mono' ((by fun_prop : Continuous fun v => Real.exp (-(ν * v)) * q v)
    |>.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun v => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hq0 v)), neg_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hq1 v)

lemma F_integral_bounds (ν : ℝ) (hν : 0 < ν) (q : ℝ → ℝ) (hqc : Continuous q)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) (T : ℝ) :
    0 ≤ ∫ v in Ioi T, Real.exp (-(ν * v)) * q v ∧
      ∫ v in Ioi T, Real.exp (-(ν * v)) * q v ≤ Real.exp (-(ν * T)) / ν := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun v _ => mul_nonneg (Real.exp_pos _).le (hq0 v)
  · have hi := exp_neg_integrableOn_Ioi T hν
    calc ∫ v in Ioi T, Real.exp (-(ν * v)) * q v ≤ ∫ v in Ioi T, Real.exp (-ν * v) :=
          setIntegral_mono_on (F_integrableOn ν T hν q hqc hq0 hq1) hi measurableSet_Ioi
            fun v _ => by rw [neg_mul]; exact mul_le_of_le_one_right (Real.exp_pos _).le (hq1 v)
      _ = Real.exp (-(ν * T)) / ν := by
          rw [integral_exp_mul_Ioi (by linarith) T]; rw [neg_mul, neg_div, div_neg, neg_neg]

lemma tail_bound (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (q : ℝ → ℝ) (hqc : Continuous q)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    ∫ v in Ioi 0, Real.exp (-(ν * v)) * q v ≤
      (∫ v in (0 : ℝ)..T, Real.exp (-(ν * v)) * q v) + Real.exp (-(ν * T)) / ν := by
  rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((F_integrableOn ν 0 hν q hqc hq0 hq1).mono_set Ioc_subset_Ioi_self)
    (F_integrableOn ν T hν q hqc hq0 hq1), intervalIntegral.integral_of_le hT]
  linarith [(F_integral_bounds ν hν q hqc hq0 hq1 T).2]

lemma riemann_lower (ν h : ℝ) (hν : 0 < ν) (hh : 0 < h) (q : ℝ → ℝ) (hq : Monotone q)
    (hqc : Continuous q) (hq0 : ∀ v, 0 ≤ q v) (U : ℕ) :
    Real.exp (-(ν * h)) * ∫ v in (0 : ℝ)..((U - 1 : ℕ) : ℝ) * h, Real.exp (-(ν * v)) * q v ≤
      h * ∑ m' ∈ Finset.Ico 1 U, Real.exp (-(ν * (m' * h))) * q (m' * h) := by
  have hcont : Continuous fun v => Real.exp (-(ν * v)) * q v := by fun_prop
  have hsplit : ∫ v in (0 : ℝ)..((U - 1 : ℕ) : ℝ) * h, Real.exp (-(ν * v)) * q v =
      ∑ k ∈ Finset.range (U - 1), ∫ v in (k * h : ℝ)..((k + 1 : ℕ) : ℝ) * h,
        Real.exp (-(ν * v)) * q v := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun v => Real.exp (-(ν * v)) * q v) (a := fun k : ℕ => (k : ℝ) * h) (n := U - 1)
      (fun k _ => hcont.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul] at this
    rw [← this]
  rw [hsplit, Finset.sum_Ico_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : (0 : ℝ) ≤ k * h := by positivity
  have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
  have hcell : ∫ v in (k * h : ℝ)..((k + 1 : ℕ) : ℝ) * h, Real.exp (-(ν * v)) * q v ≤
      ∫ v in (k * h : ℝ)..((k + 1 : ℕ) : ℝ) * h,
        Real.exp (ν * h) * (Real.exp (-(ν * (((1 + k : ℕ) : ℝ) * h))) * q (((1 + k : ℕ) : ℝ) * h)) := by
    apply intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
      intervalIntegrable_const
    intro v hv
    have e1 : Real.exp (-(ν * v)) ≤ Real.exp (ν * h) * Real.exp (-(ν * (((1 + k : ℕ) : ℝ) * h))) := by
      rw [← Real.exp_add, Real.exp_le_exp]; push_cast at hv ⊢; nlinarith [hv.1]
    have e2 : q v ≤ q (((1 + k : ℕ) : ℝ) * h) := hq (by push_cast at hv ⊢; linarith [hv.2])
    calc Real.exp (-(ν * v)) * q v ≤ (Real.exp (ν * h) * Real.exp (-(ν * (((1 + k : ℕ) : ℝ) * h))))
          * q (((1 + k : ℕ) : ℝ) * h) :=
          mul_le_mul e1 e2 (hq0 v) (by positivity)
      _ = _ := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at hcell
  have hlen : ((k + 1 : ℕ) : ℝ) * h - k * h = h := by push_cast; ring
  rw [hlen] at hcell
  calc Real.exp (-(ν * h)) * ∫ v in (k * h : ℝ)..((k + 1 : ℕ) : ℝ) * h, Real.exp (-(ν * v)) * q v
      ≤ Real.exp (-(ν * h)) * (h * (Real.exp (ν * h) *
          (Real.exp (-(ν * (((1 + k : ℕ) : ℝ) * h))) * q (((1 + k : ℕ) : ℝ) * h)))) :=
        mul_le_mul_of_nonneg_left hcell (Real.exp_pos _).le
    _ = h * (Real.exp (-(ν * (((1 + k : ℕ) : ℝ) * h))) * q (((1 + k : ℕ) : ℝ) * h)) := by
        have e : Real.exp (-(ν * h)) * Real.exp (ν * h) = 1 := by rw [← Real.exp_add]; simp
        set X := Real.exp (-(ν * (((1 + k : ℕ) : ℝ) * h))) * q (((1 + k : ℕ) : ℝ) * h)
        calc Real.exp (-(ν * h)) * (h * (Real.exp (ν * h) * X))
            = (Real.exp (-(ν * h)) * Real.exp (ν * h)) * (h * X) := by ring
          _ = h * X := by rw [e, one_mul]

lemma swap_geom (θ : ℝ) (hθ : θ ≠ 1) (U : ℕ) (φ : ℕ → ℝ) :
    ∑ u ∈ Finset.range U, θ ^ u * ∑ m' ∈ Finset.Ico 1 (u + 1), φ m' =
      ∑ m' ∈ Finset.Ico 1 U, φ m' * ((θ ^ U - θ ^ m') / (θ - 1)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.Ico 1 U) (s' := fun m' => Finset.Ico m' U)]
  · refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [← geom_sum_Ico hθ (Finset.mem_Ico.1 hm').2.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  · intro u m'
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

lemma Wq_lower (ν h η1 : ℝ) (N U : ℕ) (hν : 0 < ν) (hh : 0 < h) (hνh : h * ν ≤ 1)
    (hNh : (N : ℝ) * (h * ν) ^ 2 ≤ 1) (hUN : U ≤ N) (hη : 0 ≤ η1) (q : ℝ → ℝ)
    (hq : Monotone q) (hqc : Continuous q) (hq0 : ∀ v, 0 ≤ v → 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    (∫ v in Ioi 0, Real.exp (-(ν * v)) * q v) -
        (((N : ℝ) * (h * ν) ^ 2 + ν * h) / ν + Real.exp (-(ν * (((U - 1 : ℕ) : ℝ) * h))) / ν +
          U * h * (1 - h * ν) ^ U + η1 / ν) ≤
      h * ∑ m' ∈ Finset.Ico 1 U, ((1 - h * ν) ^ m' - (1 - h * ν) ^ U) * (q (m' * h) - η1) := by
  set θ := 1 - h * ν with hθdef
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by have := mul_pos hh hν; linarith
  set qt : ℝ → ℝ := fun v => q (max v 0) with hqt
  have hqtm : Monotone qt := fun a b hab => hq (max_le_max hab le_rfl)
  have hqtc : Continuous qt := hqc.comp (continuous_id.max continuous_const)
  have hqt0 : ∀ v, 0 ≤ qt v := fun v => hq0 _ (le_max_right _ _)
  have hqt1 : ∀ v, qt v ≤ 1 := fun v => hq1 _
  have hI : ∫ v in Ioi 0, Real.exp (-(ν * v)) * q v = ∫ v in Ioi 0, Real.exp (-(ν * v)) * qt v := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [hqt, max_eq_left (le_of_lt (Set.mem_Ioi.1 hv))]
  set I := ∫ v in Ioi 0, Real.exp (-(ν * v)) * qt v
  have hIb := F_integral_bounds ν hν qt hqtc hqt0 hqt1 0
  simp only [mul_zero, neg_zero, Real.exp_zero] at hIb
  have hqmh : ∀ m' : ℕ, qt (m' * h) = q (m' * h) := fun m' => by
    simp only [hqt, max_eq_left (by positivity : (0 : ℝ) ≤ m' * h)]
  have hgeo : h * ∑ m' ∈ Finset.Ico 1 U, θ ^ m' ≤ 1 / ν := by
    have hsub : Finset.Ico 1 U ⊆ Finset.range U := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    have h1 : ∑ m' ∈ Finset.Ico 1 U, θ ^ m' ≤ ∑ u ∈ Finset.range U, θ ^ u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hθ0 _)
    have hθne : θ ≠ 1 := by have := mul_pos hh hν; intro h'; simp only [θ] at h'; linarith
    rw [geom_sum_eq hθne] at h1
    have e : (θ ^ U - 1) / (θ - 1) = (1 - θ ^ U) / (h * ν) := by
      rw [show θ - 1 = -(h * ν) by simp only [θ]; ring]; field_simp; ring
    rw [e] at h1
    have : (1 - θ ^ U) / (h * ν) ≤ 1 / (h * ν) := by
      have hpos : (0 : ℝ) ≤ h * ν := (mul_pos hh hν).le
      apply div_le_div_of_nonneg_right _ hpos; have := pow_nonneg hθ0 U; linarith
    calc h * ∑ m' ∈ Finset.Ico 1 U, θ ^ m' ≤ h * (1 / (h * ν)) :=
          mul_le_mul_of_nonneg_left (h1.trans this) hh.le
      _ = 1 / ν := by field_simp
  have hcard : ((Finset.Ico 1 U).card : ℝ) ≤ U := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le U 1
  have step1 : h * ∑ m' ∈ Finset.Ico 1 U, θ ^ m' * q (m' * h) - U * h * θ ^ U - η1 / ν ≤
      h * ∑ m' ∈ Finset.Ico 1 U, (θ ^ m' - θ ^ U) * (q (m' * h) - η1) := by
    have hterm : ∀ m' ∈ Finset.Ico 1 U, θ ^ m' * q (m' * h) - θ ^ U - η1 * θ ^ m' ≤
        (θ ^ m' - θ ^ U) * (q (m' * h) - η1) := by
      intro m' _
      have := hq1 (m' * h); have := pow_nonneg hθ0 U; have := pow_nonneg hθ0 m'
      nlinarith
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    have hU : ((Finset.Ico 1 U).card : ℝ) * θ ^ U ≤ U * θ ^ U :=
      mul_le_mul_of_nonneg_right hcard (pow_nonneg hθ0 _)
    have hη' : h * (η1 * ∑ m' ∈ Finset.Ico 1 U, θ ^ m') ≤ η1 / ν := by
      rw [show h * (η1 * ∑ m' ∈ Finset.Ico 1 U, θ ^ m') = η1 * (h * ∑ m' ∈ Finset.Ico 1 U, θ ^ m')
        by ring, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hgeo hη
    nlinarith
  set κ := 1 - (N : ℝ) * (h * ν) ^ 2
  have hκ0 : 0 ≤ κ := by simp only [κ]; linarith
  have step2 : κ * (h * ∑ m' ∈ Finset.Ico 1 U, Real.exp (-(ν * (m' * h))) * qt (m' * h)) ≤
      h * ∑ m' ∈ Finset.Ico 1 U, θ ^ m' * q (m' * h) := by
    rw [mul_left_comm, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hh.le
    refine Finset.sum_le_sum fun m' hm' => ?_
    rw [hqmh]
    have hmN : (m' : ℝ) ≤ N := by
      have := (Finset.mem_Ico.1 hm').2; exact_mod_cast (by omega : m' ≤ N)
    have hpg := pow_ge_exp (h * ν) (by positivity) hνh m'
    have hq0' := hq0 (m' * h) (by positivity)
    have e1 : Real.exp (-(ν * (m' * h))) = Real.exp (-(m' * (h * ν))) := by ring_nf
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hq0'
    rw [e1]
    calc κ * Real.exp (-(m' * (h * ν))) ≤ Real.exp (-(m' * (h * ν))) * (1 - m' * (h * ν) ^ 2) := by
          rw [mul_comm]; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          simp only [κ]; nlinarith [sq_nonneg (h * ν)]
      _ ≤ θ ^ m' := hpg
  have step3 := riemann_lower ν h hν hh qt hqtm hqtc hqt0 U
  have hT : (0 : ℝ) ≤ ((U - 1 : ℕ) : ℝ) * h := by positivity
  have step4 := tail_bound ν (((U - 1 : ℕ) : ℝ) * h) hν hT qt hqtc hqt0 hqt1
  set t := Real.exp (-(ν * (((U - 1 : ℕ) : ℝ) * h))) / ν
  have ht0 : 0 ≤ t := by positivity
  set x := κ * Real.exp (-(ν * h))
  have hx0 : 0 ≤ x := mul_nonneg hκ0 (Real.exp_pos _).le
  have hx1 : x ≤ 1 := by
    have : Real.exp (-(ν * h)) ≤ 1 := by rw [Real.exp_le_one_iff]; have := mul_pos hν hh; linarith
    have : κ ≤ 1 := by simp only [κ]; have := sq_nonneg (h * ν); have : (0 : ℝ) ≤ N := by positivity
                       nlinarith
    calc x ≤ 1 * 1 := mul_le_mul ‹κ ≤ 1› ‹_› (Real.exp_pos _).le zero_le_one
      _ = 1 := by ring
  have hx2 : 1 - ((N : ℝ) * (h * ν) ^ 2 + ν * h) ≤ x := by
    have := Real.one_sub_le_exp_neg (ν * h)
    have : (1 - (N : ℝ) * (h * ν) ^ 2) * (1 - ν * h) ≤ x := by
      apply mul_le_mul_of_nonneg_left this hκ0
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ N * (h * ν) ^ 2) (mul_pos hν hh).le]
  have hS1 : x * (I - t) ≤ h * ∑ m' ∈ Finset.Ico 1 U, θ ^ m' * q (m' * h) := by
    calc x * (I - t) = κ * (Real.exp (-(ν * h)) * (I - t)) := by simp only [x]; ring
      _ ≤ κ * (Real.exp (-(ν * h)) * ∫ v in (0 : ℝ)..((U - 1 : ℕ) : ℝ) * h,
            Real.exp (-(ν * v)) * qt v) := by
          apply mul_le_mul_of_nonneg_left _ hκ0
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith
      _ ≤ κ * (h * ∑ m' ∈ Finset.Ico 1 U, Real.exp (-(ν * (m' * h))) * qt (m' * h)) :=
          mul_le_mul_of_nonneg_left step3 hκ0
      _ ≤ _ := step2
  have hfin : I - ((N : ℝ) * (h * ν) ^ 2 + ν * h) / ν - t ≤ x * (I - t) := by
    have hI1 : I ≤ 1 / ν := hIb.2
    have e : ((N : ℝ) * (h * ν) ^ 2 + ν * h) / ν = ((N : ℝ) * (h * ν) ^ 2 + ν * h) * (1 / ν) := by
      ring
    rw [e]
    have : ((N : ℝ) * (h * ν) ^ 2 + ν * h) * I ≤ ((N : ℝ) * (h * ν) ^ 2 + ν * h) * (1 / ν) :=
      mul_le_mul_of_nonneg_left hI1 (by positivity)
    nlinarith
  rw [hI]
  linarith

end T3B
end StationaryBipMatching

end T3Bpart1

section T3Bpart2

open MeasureTheory Finset
open scoped Classical

namespace StationaryBipMatching
namespace T3B

variable {m k : ℕ}
set_option linter.unusedSectionVars false

lemma abstract_ineq (B P c Z A Y X e errX : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hY : 0 ≤ Y)
    (hA : 0 ≤ A) (he : 0 ≤ e) (herr : 0 ≤ errX)
    (h1 : Real.exp (-A) ≤ Real.exp (-B) * P) (h2 : Real.exp (-B) * P ≤ Real.exp (-A) * Real.exp e)
    (h3 : Real.exp (-B) * P ≤ 1) (hZ : P * X ≤ Z) (hX : Y - errX ≤ X) :
    Real.exp (-B) * (P - c * Z) ≤ Real.exp (-A) * (1 - c * Y) + (Real.exp e - 1) + errX := by
  set Q := Real.exp (-B) * P
  have hB := Real.exp_pos (-B)
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le.trans h1
  have s1 : Real.exp (-B) * (P - c * Z) ≤ Q - c * (Q * X) := by
    have : Real.exp (-B) * (P * X) ≤ Real.exp (-B) * Z := mul_le_mul_of_nonneg_left hZ hB.le
    have : c * (Real.exp (-B) * (P * X)) ≤ c * (Real.exp (-B) * Z) := mul_le_mul_of_nonneg_left this hc0
    simp only [Q]; nlinarith
  have s2 : Q - c * (Q * X) ≤ Q - c * (Q * Y) + errX := by
    have : Q * (Y - errX) ≤ Q * X := mul_le_mul_of_nonneg_left hX hQ0
    have : c * (Q * errX) ≤ errX := by
      have : Q * errX ≤ errX := mul_le_of_le_one_left herr h3
      calc c * (Q * errX) ≤ 1 * (Q * errX) := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hQ0 herr)
        _ ≤ errX := by linarith
    nlinarith
  have s3 : c * (Real.exp (-A) * Y) ≤ c * (Q * Y) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hY) hc0
  have s4 : Q ≤ Real.exp (-A) + (Real.exp e - 1) := by
    have hA1 : Real.exp (-A) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have he1 : 0 ≤ Real.exp e - 1 := by linarith [Real.add_one_le_exp e]
    nlinarith [Real.exp_pos (-A)]
  nlinarith

lemma expChord_mem (M : ℝ) (hM : 0 ≤ M) : 0 ≤ expChord M ∧ expChord M ≤ 1 := by
  unfold expChord
  split_ifs with h0
  · norm_num
  · have hM' : 0 < M := lt_of_le_of_ne hM (Ne.symm h0)
    have h1 := Real.one_sub_le_exp_neg M
    have h2 : Real.exp (-M) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one hM']; linarith

lemma integral_bounds' (ν : ℝ) (hν : 0 < ν) (q : ℝ → ℝ) (hqc : Continuous q)
    (hq0 : ∀ v, 0 ≤ v → 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    0 ≤ ∫ v in Set.Ioi 0, Real.exp (-(ν * v)) * q v ∧
      ∫ v in Set.Ioi 0, Real.exp (-(ν * v)) * q v ≤ 1 / ν := by
  have hI : ∫ v in Set.Ioi 0, Real.exp (-(ν * v)) * q v =
      ∫ v in Set.Ioi 0, Real.exp (-(ν * v)) * q (max v 0) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [max_eq_left (le_of_lt (Set.mem_Ioi.1 hv))]
  rw [hI]
  have := F_integral_bounds ν hν (fun v => q (max v 0)) (hqc.comp (continuous_id.max continuous_const))
    (fun v => hq0 _ (le_max_right _ _)) (fun v => hq1 _) 0
  simpa using this

section Main
variable (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
variable (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j)

include hgam in
lemma cmpGamma_nonneg (i : Fin m) : 0 ≤ cmpGamma gam E i :=
  Finset.sum_nonneg fun j _ => (hgam j).le

include hmu hgam in
lemma cmpNu_pos (i : Fin m) : 0 < cmpNu mu gam E i := by
  unfold cmpNu; linarith [hmu i, cmpGamma_nonneg gam E hgam i]

include hlam hmu hgam in
lemma halfLoad_nonneg (i : Fin m) : 0 ≤ cmpHalfLoad lam mu gam E i := by
  unfold cmpHalfLoad; have := cmpNu_pos mu gam E hmu hgam i; have := hlam i; positivity


lemma cmpLoad_eq (j : Fin k) :
    cmpLoad lam mu gam E j =
      2 * ∑ i ∈ Finset.univ.filter (fun i => E i j), cmpHalfLoad lam mu gam E i := by
  unfold cmpLoad cmpHalfLoad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : cmpNu mu gam E i = 0
  · simp [h]
  · field_simp


noncomputable def aP (L : ℕ) (h : ℝ) (i : Fin m) : ℝ :=
  L * (pI lam L h i / (pI lam L h i + rI mu gam E h i))


noncomputable def thP (L : ℕ) (h : ℝ) (i : Fin m) : ℝ := 1 - pI lam L h i - rI mu gam E h i

variable (L : ℕ) (h : ℝ)


structure Good : Prop where
  hL : 1 ≤ L
  hh : 0 < h
  hpr : ∀ i, pI lam L h i + rI mu gam E h i ≤ 1

variable {lam mu gam E L h}

include hlam hmu hgam in
lemma Good.p_pos (hG : Good lam mu gam E L h) (i : Fin m) : 0 < pI lam L h i := by
  unfold pI; have := hlam i; have := hG.hh; have : (1 : ℝ) ≤ L := by exact_mod_cast hG.hL
  positivity

include hmu hgam in
lemma Good.r_pos (hG : Good lam mu gam E L h) (i : Fin m) : 0 < rI mu gam E h i := by
  unfold rI; have := cmpNu_pos mu gam E hmu hgam i; have := hG.hh; positivity

include hlam hmu hgam in
lemma Good.closed (hG : Good lam mu gam E L h) (i : Fin m) (n : ℕ) :
    fI lam mu gam E L h i n =
        1 - pI lam L h i / (pI lam L h i + rI mu gam E h i) * (1 - thP lam mu gam E L h i ^ n) ∧
      gI lam mu gam E L h i n =
        (1 - pI lam L h i / (pI lam L h i + rI mu gam E h i)) * (1 - thP lam mu gam E L h i ^ n) := by
  have := (hG.p_pos hlam hmu hgam i); have := (hG.r_pos hmu hgam i)
  exact fg_closed _ _ (by positivity) n

include hlam hmu hgam in
lemma Good.thP_mem (hG : Good lam mu gam E L h) (i : Fin m) :
    0 ≤ thP lam mu gam E L h i ∧ thP lam mu gam E L h i ≤ 1 := by
  have := hG.p_pos hlam hmu hgam i; have := hG.r_pos hmu hgam i; have := hG.hpr i
  unfold thP; constructor <;> linarith

include hlam hmu hgam in
lemma Good.aP_le (hG : Good lam mu gam E L h) (i : Fin m) :
    0 ≤ aP lam mu gam E L h i ∧ aP lam mu gam E L h i ≤ cmpHalfLoad lam mu gam E i := by
  have hp := hG.p_pos hlam hmu hgam i; have hr := hG.r_pos hmu hgam i
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hG.hL
  have hν := cmpNu_pos mu gam E hmu hgam i
  have e : cmpHalfLoad lam mu gam E i = L * (pI lam L h i / rI mu gam E h i) := by
    unfold cmpHalfLoad pI rI; have := hG.hh; field_simp
  unfold aP; rw [e]
  constructor
  · positivity
  · gcongr; linarith

include hlam hmu hgam in

lemma TN_lower (hG : Good lam mu gam E L h) (j : Fin k) (N : ℕ) :
    Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => E i j), cmpHalfLoad lam mu gam E i)) ≤
      ∏ i ∈ Finset.univ.filter (fun i => E i j), (fI lam mu gam E L h i N) ^ L := by
  rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
  have hp := hG.p_pos hlam hmu hgam i; have hr := hG.r_pos hmu hgam i
  obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
  have hf : pI lam L h i / (pI lam L h i + rI mu gam E h i) * (1 - thP lam mu gam E L h i ^ N) ≤
      pI lam L h i / (pI lam L h i + rI mu gam E h i) := by
    apply mul_le_of_le_one_right (by positivity)
    have := pow_nonneg t0 N; linarith
  have h1 : rI mu gam E h i / (pI lam L h i + rI mu gam E h i) ≤ fI lam mu gam E L h i N := by
    rw [(hG.closed hlam hmu hgam i N).1]
    have : rI mu gam E h i / (pI lam L h i + rI mu gam E h i) =
        1 - pI lam L h i / (pI lam L h i + rI mu gam E h i) := by field_simp; ring
    linarith
  have h2 := exp_neg_div_le _ _ hp.le hr
  have e : cmpHalfLoad lam mu gam E i = L * (pI lam L h i / rI mu gam E h i) := by
    have : (0 : ℝ) < L := by have := hG.hL; exact_mod_cast this
    unfold cmpHalfLoad pI rI; have := hG.hh; have := cmpNu_pos mu gam E hmu hgam i; field_simp
  rw [← Real.exp_neg, e, neg_mul_eq_mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (h2.trans h1) L

include hlam hmu hgam in

lemma TN_upper (hG : Good lam mu gam E L h) (j : Fin k) (N : ℕ) :
    ∏ i ∈ Finset.univ.filter (fun i => E i j), (fI lam mu gam E L h i N) ^ L ≤
      Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => E i j),
        aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ N))) := by
  rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · have hp := hG.p_pos hlam hmu hgam i; have hr := hG.r_pos hmu hgam i
    exact pow_nonneg (fg_bounds _ _ hp hr.le (hG.hpr i) N).1 _
  · have hp := hG.p_pos hlam hmu hgam i; have hr := hG.r_pos hmu hgam i
    obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
    rw [(hG.closed hlam hmu hgam i N).1, ← Real.exp_neg]
    have hπ1 : pI lam L h i / (pI lam L h i + rI mu gam E h i) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    have hu : 1 - thP lam mu gam E L h i ^ N ≤ 1 := by have := pow_nonneg t0 N; linarith
    have hx : pI lam L h i / (pI lam L h i + rI mu gam E h i) * (1 - thP lam mu gam E L h i ^ N)
        ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hπ1 hu (by have := pow_le_one₀ t0 t1 (n := N); linarith)
            zero_le_one
        _ = 1 := by ring
    have := one_sub_pow_le_exp _ hx L
    unfold aP
    rw [mul_assoc]; exact this

include hlam hmu hgam in
lemma TN_le_one (hG : Good lam mu gam E L h) (j : Fin k) (N : ℕ) :
    ∏ i ∈ Finset.univ.filter (fun i => E i j), (fI lam mu gam E L h i N) ^ L ≤ 1 := by
  refine Finset.prod_le_one (fun i _ => ?_) fun i _ => ?_
  · have hp := hG.p_pos hlam hmu hgam i; have hr := hG.r_pos hmu hgam i
    exact pow_nonneg (fg_bounds _ _ hp hr.le (hG.hpr i) N).1 _
  · have hp := hG.p_pos hlam hmu hgam i; have hr := hG.r_pos hmu hgam i
    have b := fg_bounds _ _ hp hr.le (hG.hpr i) N
    exact pow_le_one₀ b.1 b.2.1


noncomputable def piP (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ)
    (h : ℝ) (i : Fin m) : ℝ :=
  pI lam L h i / (pI lam L h i + rI mu gam E h i)


noncomputable def qterm (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (j kk : Fin k) (v : ℝ) (i : Fin m) : ℝ :=
  if E i kk ∧ E i j then cmpHalfLoad lam mu gam E i * (1 - Real.exp (-(cmpNu mu gam E i * v)))
  else if E i kk then cmpHalfLoad lam mu gam E i else 0

lemma cmpQ_eq (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (j kk : Fin k)
    (v : ℝ) : cmpQ lam mu gam E j kk v = 1 - Real.exp (-(∑ i, qterm lam mu gam E j kk v i)) := by
  unfold cmpQ
  congr 3
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qterm
  by_cases hk : E i kk <;> by_cases hj : E i j <;> simp [hk, hj]


noncomputable def epsQ (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ)
    (h : ℝ) (M : ℕ) (i : Fin m) : ℝ :=
  (cmpHalfLoad lam mu gam E i - aP lam mu gam E L h i) +
    cmpHalfLoad lam mu gam E i * thP lam mu gam E L h i ^ M +
    cmpHalfLoad lam mu gam E i * piP lam mu gam E L h i

include hlam hmu hgam in
lemma thP_pow_le_exp (hG : Good lam mu gam E L h) (i : Fin m) (n : ℕ) :
    thP lam mu gam E L h i ^ n ≤ Real.exp (-(cmpNu mu gam E i * (n * h))) := by
  obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
  have hp := hG.p_pos hlam hmu hgam i
  have h1 : thP lam mu gam E L h i ≤ Real.exp (-(h * cmpNu mu gam E i)) := by
    have := Real.one_sub_le_exp_neg (h * cmpNu mu gam E i)
    unfold thP rI at *; linarith
  calc thP lam mu gam E L h i ^ n ≤ Real.exp (-(h * cmpNu mu gam E i)) ^ n :=
        pow_le_pow_left₀ t0 h1 n
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

include hlam hmu hgam in
lemma qdisc_lower (hG : Good lam mu gam E L h) (j kk : Fin k) (N n M : ℕ) (hn : n ≤ N)
    (hnM : M ≤ n) :
    ∑ i, qterm lam mu gam E j kk (((N - n : ℕ) : ℝ) * h) i -
        ∑ i, epsQ lam mu gam E L h M i ≤
      ∑ i, (L : ℝ) * t2dec lam mu gam E L h j kk N n i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := hG.p_pos hlam hmu hgam i; have hr := hG.r_pos hmu hgam i
  obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
  obtain ⟨a0, a1⟩ := hG.aP_le hlam hmu hgam i
  have ha := halfLoad_nonneg lam mu gam E hlam hmu hgam i
  have hπ0 : 0 ≤ piP lam mu gam E L h i := by unfold piP; positivity
  have hπ1 : piP lam mu gam E L h i ≤ 1 := by
    unfold piP; exact (div_le_one (by positivity)).2 (by linarith)
  have hθn : thP lam mu gam E L h i ^ n ≤ thP lam mu gam E L h i ^ M := pow_le_pow_of_le_one t0 t1 hnM
  have hθn0 := pow_nonneg t0 n
  have hθn1 : thP lam mu gam E L h i ^ n ≤ 1 := pow_le_one₀ t0 t1
  have hLf : (L : ℝ) * (1 - fI lam mu gam E L h i n) =
      aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ n) := by
    rw [(hG.closed hlam hmu hgam i n).1]; unfold aP; ring
  have hg : gI lam mu gam E L h i (N - n) =
      (1 - piP lam mu gam E L h i) * (1 - thP lam mu gam E L h i ^ (N - n)) :=
    (hG.closed hlam hmu hgam i (N - n)).2
  have hθNn := thP_pow_le_exp hlam hmu hgam hG i (N - n)
  have hε : 0 ≤ epsQ lam mu gam E L h M i := by
    unfold epsQ; have := pow_nonneg t0 M; have := mul_nonneg ha this
    have := mul_nonneg ha hπ0; linarith
  have key0 : aP lam mu gam E L h i - cmpHalfLoad lam mu gam E i * thP lam mu gam E L h i ^ M ≤
      aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ n) := by
    have : aP lam mu gam E L h i * thP lam mu gam E L h i ^ n ≤
        cmpHalfLoad lam mu gam E i * thP lam mu gam E L h i ^ M :=
      mul_le_mul a1 hθn hθn0 ha
    nlinarith
  have key1 : cmpHalfLoad lam mu gam E i - epsQ lam mu gam E L h M i ≤
      aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ n) := by
    unfold epsQ
    have : aP lam mu gam E L h i * thP lam mu gam E L h i ^ n ≤
        cmpHalfLoad lam mu gam E i * thP lam mu gam E L h i ^ M :=
      mul_le_mul a1 hθn hθn0 ha
    have := mul_nonneg ha hπ0
    nlinarith
  unfold qterm t2dec
  by_cases hk : E i kk <;> by_cases hj : E i j
  · simp only [hk, hj, and_self, if_true]
    set X1 := aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ n) *
      (1 - piP lam mu gam E L h i)
    set Y0 := 1 - Real.exp (-(cmpNu mu gam E i * (((N - n : ℕ) : ℝ) * h)))
    have hX1 : cmpHalfLoad lam mu gam E i - epsQ lam mu gam E L h M i ≤ X1 := by
      have : aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ n) *
          piP lam mu gam E L h i ≤ cmpHalfLoad lam mu gam E i * piP lam mu gam E L h i := by
        apply mul_le_mul_of_nonneg_right _ hπ0
        calc _ ≤ aP lam mu gam E L h i * 1 := mul_le_mul_of_nonneg_left (by linarith) a0
          _ ≤ _ := by linarith
      have e : X1 = aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ n) -
          aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ n) * piP lam mu gam E L h i := by
        simp only [X1]; ring
      unfold epsQ; rw [e]; linarith [key0, this]
    have hX10 : 0 ≤ X1 := mul_nonneg (mul_nonneg a0 (by linarith)) (by linarith)
    have hY0 : 0 ≤ Y0 := by
      simp only [Y0]; rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
      have := cmpNu_pos mu gam E hmu hgam i; have := hG.hh; positivity
    have hY1 : Y0 ≤ 1 := by simp only [Y0]; have := Real.exp_pos (-(cmpNu mu gam E i * (((N - n : ℕ) : ℝ) * h))); linarith
    have hYY : Y0 ≤ 1 - thP lam mu gam E L h i ^ (N - n) := by simp only [Y0]; linarith
    rw [show (L : ℝ) * ((1 - fI lam mu gam E L h i n) * gI lam mu gam E L h i (N - n)) =
      X1 * (1 - thP lam mu gam E L h i ^ (N - n)) by rw [← mul_assoc, hLf, hg]; simp only [X1]; ring]
    calc cmpHalfLoad lam mu gam E i * Y0 - epsQ lam mu gam E L h M i
        ≤ (cmpHalfLoad lam mu gam E i - epsQ lam mu gam E L h M i) * Y0 := by nlinarith
      _ ≤ X1 * Y0 := mul_le_mul_of_nonneg_right hX1 hY0
      _ ≤ X1 * (1 - thP lam mu gam E L h i ^ (N - n)) := mul_le_mul_of_nonneg_left hYY hX10
  · simp only [hk, hj, and_false, if_true, if_false]
    rw [hLf]; exact key1
  · simp only [hk, hj, false_and, if_false, mul_zero]; linarith
  · simp only [hk, hj, false_and, if_false, mul_zero]; linarith

include hlam hmu hgam in

lemma G_lower (hG : Good lam mu gam E L h) (j kk : Fin k) (N n M : ℕ) (hn : n ≤ N)
    (hnM : M ≤ n) :
    ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j)) (fun _ _ => false) *
        (cmpQ lam mu gam E j kk (((N - n : ℕ) : ℝ) * h) -
          (Real.exp (∑ i, epsQ lam mu gam E L h M i) - 1)) ≤
      ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j)) (fun _ _ => false) -
      ((topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
        ((topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j)) x))
          (fun _ _ => false) := by
  have hpr : ∀ i, 0 < pI lam L h i ∧ 0 ≤ rI mu gam E h i ∧ pI lam L h i + rI mu gam E h i ≤ 1 :=
    fun i => ⟨hG.p_pos hlam hmu hgam i, (hG.r_pos hmu hgam i).le, hG.hpr i⟩
  have hT2 := T2_le lam mu gam E L h j kk N n hn hpr
  set TN := ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j)) (fun _ _ => false)
  have hTN0 : 0 ≤ TN := by
    simp only [TN]; rw [TN_eq]
    exact Finset.prod_nonneg fun i _ => pow_nonneg
      (fg_bounds _ _ (hpr i).1 (hpr i).2.1 (hpr i).2.2 N).1 _
  have hq := qdisc_lower hlam hmu hgam hG j kk N n M hn hnM
  set Q := ∑ i, qterm lam mu gam E j kk (((N - n : ℕ) : ℝ) * h) i
  set η := ∑ i, epsQ lam mu gam E L h M i
  have hQ0 : 0 ≤ Q := by
    simp only [Q]
    refine Finset.sum_nonneg fun i _ => ?_
    unfold qterm
    have ha := halfLoad_nonneg lam mu gam E hlam hmu hgam i
    have : Real.exp (-(cmpNu mu gam E i * (((N - n : ℕ) : ℝ) * h))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      have := cmpNu_pos mu gam E hmu hgam i; have := hG.hh; positivity
    split_ifs
    · exact mul_nonneg ha (by linarith)
    · exact ha
    · exact le_rfl
  have hexp : Real.exp (-(∑ i, (L : ℝ) * t2dec lam mu gam E L h j kk N n i)) ≤
      Real.exp (-Q) * Real.exp η := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  rw [cmpQ_eq]
  have hEQ : Real.exp (-Q) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hη : 0 ≤ Real.exp η - 1 := by
    have : 0 ≤ η := Finset.sum_nonneg fun i _ => by
      have hp := hG.p_pos hlam hmu hgam i
      obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
      obtain ⟨a0, a1⟩ := hG.aP_le hlam hmu hgam i
      have ha := halfLoad_nonneg lam mu gam E hlam hmu hgam i
      have hπ0 : 0 ≤ piP lam mu gam E L h i := by
        unfold piP; have := hG.r_pos hmu hgam i; positivity
      unfold epsQ; have := mul_nonneg ha (pow_nonneg t0 M); have := mul_nonneg ha hπ0; linarith
    linarith [Real.add_one_le_exp η]
  have : TN * Real.exp (-(∑ i, (L : ℝ) * t2dec lam mu gam E L h j kk N n i)) ≤
      TN * (Real.exp (-Q) * Real.exp η) := mul_le_mul_of_nonneg_left hexp hTN0
  have h3 : Real.exp (-Q) * Real.exp η ≤ Real.exp (-Q) + (Real.exp η - 1) := by
    nlinarith [Real.exp_pos (-Q)]
  nlinarith

include hlam hmu hgam in
lemma cmpQ_props (j kk : Fin k) :
    Monotone (cmpQ lam mu gam E j kk) ∧ Continuous (cmpQ lam mu gam E j kk) ∧
      (∀ v, 0 ≤ v → 0 ≤ cmpQ lam mu gam E j kk v) ∧ (∀ v, cmpQ lam mu gam E j kk v ≤ 1) := by
  have hq : cmpQ lam mu gam E j kk = fun v => 1 - Real.exp (-(∑ i, qterm lam mu gam E j kk v i)) :=
    funext fun v => cmpQ_eq lam mu gam E j kk v
  rw [hq]
  have hmono : ∀ i, Monotone fun v => qterm lam mu gam E j kk v i := by
    intro i a b hab
    unfold qterm
    have ha := halfLoad_nonneg lam mu gam E hlam hmu hgam i
    have hν := cmpNu_pos mu gam E hmu hgam i
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ ha
      have : Real.exp (-(cmpNu mu gam E i * b)) ≤ Real.exp (-(cmpNu mu gam E i * a)) := by
        rw [Real.exp_le_exp]; nlinarith
      linarith
    · exact le_rfl
    · exact le_rfl
  have hnn : ∀ i v, 0 ≤ v → 0 ≤ qterm lam mu gam E j kk v i := by
    intro i v hv
    unfold qterm
    have ha := halfLoad_nonneg lam mu gam E hlam hmu hgam i
    have hν := cmpNu_pos mu gam E hmu hgam i
    have : Real.exp (-(cmpNu mu gam E i * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    split_ifs
    · exact mul_nonneg ha (by linarith)
    · exact ha
    · exact le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    have : ∑ i, qterm lam mu gam E j kk a i ≤ ∑ i, qterm lam mu gam E j kk b i :=
      Finset.sum_le_sum fun i _ => hmono i hab
    simp only
    have := Real.exp_le_exp.2 (neg_le_neg this)
    linarith
  · have hc : ∀ i, Continuous fun v => qterm lam mu gam E j kk v i := by
      intro i; unfold qterm; split_ifs <;> fun_prop
    have : Continuous fun v => ∑ i, qterm lam mu gam E j kk v i :=
      continuous_finsetSum _ fun i _ => hc i
    fun_prop
  · intro v hv
    simp only
    have : 0 ≤ ∑ i, qterm lam mu gam E j kk v i := Finset.sum_nonneg fun i _ => hnn i v hv
    have : Real.exp (-(∑ i, qterm lam mu gam E j kk v i)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    linarith
  · intro v; simp only; linarith [Real.exp_pos (-(∑ i, qterm lam mu gam E j kk v i))]

include hlam hmu hgam in
lemma T2_le_TN (hG : Good lam mu gam E L h) (j kk : Fin k) (N n : ℕ) (hn : n ≤ N) :
    ((topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
      ((topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j)) x))
        (fun _ _ => false) ≤
      ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j)) (fun _ _ => false) := by
  have hpr : ∀ i, 0 < pI lam L h i ∧ 0 ≤ rI mu gam E h i ∧ pI lam L h i + rI mu gam E h i ≤ 1 :=
    fun i => ⟨hG.p_pos hlam hmu hgam i, (hG.r_pos hmu hgam i).le, hG.hpr i⟩
  have hT2 := T2_le lam mu gam E L h j kk N n hn hpr
  have hTN0 : 0 ≤ ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j))
      (fun _ _ => false) := by
    rw [TN_eq]
    exact Finset.prod_nonneg fun i _ => pow_nonneg
      (fg_bounds _ _ (hpr i).1 (hpr i).2.1 (hpr i).2.2 N).1 _
  have hd : 0 ≤ ∑ i, (L : ℝ) * t2dec lam mu gam E L h j kk N n i := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ?_
    have b1 := fg_bounds _ _ (hpr i).1 (hpr i).2.1 (hpr i).2.2 n
    have b2 := fg_bounds _ _ (hpr i).1 (hpr i).2.1 (hpr i).2.2 (N - n)
    unfold t2dec fI gI
    split_ifs
    · exact mul_nonneg (by linarith) b2.2.2.1
    · linarith
    · exact le_rfl
  have : Real.exp (-(∑ i, (L : ℝ) * t2dec lam mu gam E L h j kk N n i)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  nlinarith

include hlam hmu hgam in
lemma outer_lower (hG : Good lam mu gam E L h) (j : Fin k) (N U : ℕ) (hUN : U ≤ N) (i : Fin m) :
    ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j)) (fun _ _ => false) *
      (cmpHalfLoad lam mu gam E i * ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk *
        (h * ∑ m' ∈ Finset.Ico 1 U, ((1 - h * cmpNu mu gam E i) ^ m' -
          (1 - h * cmpNu mu gam E i) ^ U) * (cmpQ lam mu gam E j kk (m' * h) -
            (Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1)))) ≤
    h * (lam i / 2) * ∑ u ∈ Finset.range N, (1 - h * cmpNu mu gam E i) ^ u *
      (h * ∑ n ∈ Finset.Ico (N - u) N, ∑ kk ∈ Finset.univ.filter (fun kk => E i kk),
        gam kk * (((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j))
          (fun _ _ => false) -
          ((topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
            ((topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j)) x))
              (fun _ _ => false))) := by
  set TN := ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j)) (fun _ _ => false)
  set T2 : ℕ → Fin k → ℝ := fun n kk => ((topStep lam mu gam E L h)^[n]
    (fun x => cmpTE E (slotCount x) kk *
      ((topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j)) x))
        (fun _ _ => false) with hT2def
  set θ := 1 - h * cmpNu mu gam E i
  set η1 := Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1
  set φ : ℕ → ℝ := fun m' => ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk *
    (cmpQ lam mu gam E j kk (m' * h) - η1) with hφ
  have hν := cmpNu_pos mu gam E hmu hgam i
  have hh := hG.hh
  have hθ0 : 0 ≤ θ := by
    have := hG.hpr i; have := hG.p_pos hlam hmu hgam i; simp only [θ]; unfold rI at *; linarith
  have hθne : θ ≠ 1 := by intro h'; simp only [θ] at h'; have := mul_pos hh hν; linarith
  have hinner0 : ∀ u, 0 ≤ h * ∑ n ∈ Finset.Ico (N - u) N,
      ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk * (TN - T2 n kk) := by
    intro u
    refine mul_nonneg hh.le (Finset.sum_nonneg fun n hn => Finset.sum_nonneg fun kk _ => ?_)
    have hnN : n ≤ N := (Finset.mem_Ico.1 hn).2.le
    exact mul_nonneg (hgam kk).le (sub_nonneg.2 (T2_le_TN hlam hmu hgam hG j kk N n hnN))
  have hinner : ∀ u < U, TN * (h * ∑ m' ∈ Finset.Ico 1 (u + 1), φ m') ≤
      h * ∑ n ∈ Finset.Ico (N - u) N,
        ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk * (TN - T2 n kk) := by
    intro u hu
    have hrefl : ∑ n ∈ Finset.Ico (N - u) N, φ (N - n) = ∑ m' ∈ Finset.Ico 1 (u + 1), φ m' := by
      rw [Finset.sum_Ico_reflect φ (N - u) (Nat.le_succ N),
        show N + 1 - N = 1 by omega, show N + 1 - (N - u) = u + 1 by omega]
    rw [← hrefl, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_Ico.1 hn).2.le
    have hnM : N - U ≤ n := by have := (Finset.mem_Ico.1 hn).1; omega
    simp only [hφ, Finset.mul_sum]
    refine Finset.sum_le_sum fun kk _ => ?_
    have hG' := G_lower hlam hmu hgam hG j kk N n (N - U) hnN hnM
    have : TN * (h * (gam kk * (cmpQ lam mu gam E j kk (((N - n : ℕ) : ℝ) * h) - η1))) =
        h * gam kk * (TN * (cmpQ lam mu gam E j kk (((N - n : ℕ) : ℝ) * h) - η1)) := by ring
    rw [this, show h * (gam kk * (TN - T2 n kk)) = h * gam kk * (TN - T2 n kk) by ring]
    exact mul_le_mul_of_nonneg_left hG' (mul_nonneg hh.le (hgam kk).le)
  have hsub : Finset.range U ⊆ Finset.range N := Finset.range_subset_range.2 hUN
  have step1 : ∑ u ∈ Finset.range U, θ ^ u * (TN * (h * ∑ m' ∈ Finset.Ico 1 (u + 1), φ m')) ≤
      ∑ u ∈ Finset.range N, θ ^ u * (h * ∑ n ∈ Finset.Ico (N - u) N,
        ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk * (TN - T2 n kk)) := by
    calc _ ≤ ∑ u ∈ Finset.range U, θ ^ u * (h * ∑ n ∈ Finset.Ico (N - u) N,
          ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk * (TN - T2 n kk)) :=
          Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left (hinner u (Finset.mem_range.1 hu)) (pow_nonneg hθ0 _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
          mul_nonneg (pow_nonneg hθ0 _) (hinner0 u)
  have hswap : ∑ u ∈ Finset.range U, θ ^ u * (TN * (h * ∑ m' ∈ Finset.Ico 1 (u + 1), φ m')) =
      TN * h * ∑ m' ∈ Finset.Ico 1 U, φ m' * ((θ ^ U - θ ^ m') / (θ - 1)) := by
    rw [← swap_geom θ hθne U φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have hrhs : cmpHalfLoad lam mu gam E i * ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk *
      (h * ∑ m' ∈ Finset.Ico 1 U, (θ ^ m' - θ ^ U) * (cmpQ lam mu gam E j kk (m' * h) - η1)) =
      h * (lam i / 2) * (h * ∑ m' ∈ Finset.Ico 1 U, φ m' * ((θ ^ U - θ ^ m') / (θ - 1))) := by
    simp only [hφ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun kk _ => ?_
    have e : θ - 1 = -(h * cmpNu mu gam E i) := by simp only [θ]; ring
    rw [e]; unfold cmpHalfLoad; field_simp; ring
  rw [hrhs]
  calc TN * (h * (lam i / 2) * (h * ∑ m' ∈ Finset.Ico 1 U, φ m' * ((θ ^ U - θ ^ m') / (θ - 1))))
      = h * (lam i / 2) * ∑ u ∈ Finset.range U, θ ^ u *
          (TN * (h * ∑ m' ∈ Finset.Ico 1 (u + 1), φ m')) := by rw [hswap]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left step1 (by have := hlam i; positivity)

include hlam hmu hgam in
lemma geomB (hh : 0 < h) (N : ℕ) (i : Fin m) :
    h * (lam i / 2) * ∑ u ∈ Finset.range N, (1 - h * cmpNu mu gam E i) ^ u =
      cmpHalfLoad lam mu gam E i * (1 - (1 - h * cmpNu mu gam E i) ^ N) := by
  have hν := cmpNu_pos mu gam E hmu hgam i
  have hne : (1 - h * cmpNu mu gam E i) ≠ 1 := by intro h'; have := mul_pos hh hν; linarith
  rw [geom_sum_eq hne]
  unfold cmpHalfLoad
  field_simp
  ring


noncomputable def errW (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ)
    (h : ℝ) (N U : ℕ) (i : Fin m) : ℝ :=
  ((N : ℝ) * (h * cmpNu mu gam E i) ^ 2 + cmpNu mu gam E i * h) / cmpNu mu gam E i +
    Real.exp (-(cmpNu mu gam E i * (((U - 1 : ℕ) : ℝ) * h))) / cmpNu mu gam E i +
    U * h * (1 - h * cmpNu mu gam E i) ^ U +
    (Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1) / cmpNu mu gam E i


noncomputable def errE (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ)
    (h : ℝ) (N : ℕ) (j : Fin k) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => E i j),
    ((cmpHalfLoad lam mu gam E i - (1 - N * h * lam i / (2 * L)) *
        (cmpHalfLoad lam mu gam E i * (1 - (1 - h * cmpNu mu gam E i) ^ N))) +
      (cmpHalfLoad lam mu gam E i - aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ N)))


noncomputable def errXd (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ)
    (h : ℝ) (N U : ℕ) (j : Fin k) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => E i j), cmpHalfLoad lam mu gam E i * cmpGamma gam E i *
    ((N * h * lam i / (2 * L)) / cmpNu mu gam E i + errW lam mu gam E L h N U i)

include hlam hmu hgam in
lemma epsQ_nonneg (hG : Good lam mu gam E L h) (M : ℕ) (i : Fin m) :
    0 ≤ epsQ lam mu gam E L h M i := by
  have hp := hG.p_pos hlam hmu hgam i
  obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
  obtain ⟨a0, a1⟩ := hG.aP_le hlam hmu hgam i
  have ha := halfLoad_nonneg lam mu gam E hlam hmu hgam i
  have hπ0 : 0 ≤ piP lam mu gam E L h i := by
    unfold piP; have := hG.r_pos hmu hgam i; positivity
  unfold epsQ; have := mul_nonneg ha (pow_nonneg t0 M); have := mul_nonneg ha hπ0; linarith

include hlam hmu hgam in
lemma errW_nonneg (hG : Good lam mu gam E L h) (N U : ℕ) (i : Fin m)
    (hθ : h * cmpNu mu gam E i ≤ 1) : 0 ≤ errW lam mu gam E L h N U i := by
  have hν := cmpNu_pos mu gam E hmu hgam i
  have hh := hG.hh
  have hη : 0 ≤ Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1 := by
    have : 0 ≤ ∑ l, epsQ lam mu gam E L h (N - U) l :=
      Finset.sum_nonneg fun l _ => epsQ_nonneg hlam hmu hgam hG _ l
    linarith [Real.add_one_le_exp (∑ l, epsQ lam mu gam E L h (N - U) l)]
  have : 0 ≤ (1 - h * cmpNu mu gam E i) ^ U := pow_nonneg (by linarith) U
  unfold errW
  positivity

include hlam hmu hgam in
lemma disc_bound (hG : Good lam mu gam E L h) (N U : ℕ) (hUN : U ≤ N)
    (hθ : ∀ i, h * cmpNu mu gam E i ≤ 1) (hNh : ∀ i, (N : ℝ) * (h * cmpNu mu gam E i) ^ 2 ≤ 1)
    (hρ : ∀ i, N * h * lam i / (2 * L) ≤ 1) (j : Fin k) :
    slotDiscBound lam mu gam E L h N j ≤ cmpPhi lam mu gam E j +
      (Real.exp (errE lam mu gam E L h N j) - 1) + errXd lam mu gam E L h N U j := by
  have hh := hG.hh
  have hLpos : (0 : ℝ) < L := by have := hG.hL; exact_mod_cast this
  have ha := fun i => halfLoad_nonneg lam mu gam E hlam hmu hgam i
  have hν := fun i => cmpNu_pos mu gam E hmu hgam i
  have hρ0 : ∀ i, 0 ≤ N * h * lam i / (2 * L) := fun i => by have := hlam i; positivity
  have hθ0 : ∀ i, 0 ≤ (1 - h * cmpNu mu gam E i) := fun i => by linarith [hθ i]
  have hθN : ∀ i, 0 ≤ (1 - h * cmpNu mu gam E i) ^ N ∧ (1 - h * cmpNu mu gam E i) ^ N ≤ 1 :=
    fun i => ⟨pow_nonneg (hθ0 i) N, pow_le_one₀ (hθ0 i) (by have := mul_pos hh (hν i); linarith)⟩
  have hA : 0 ≤ cmpLoad lam mu gam E j := by
    rw [cmpLoad_eq]; exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => ha i)
  have hqp := fun kk => cmpQ_props (E := E) hlam hmu hgam j kk
  have hIb : ∀ i kk, 0 ≤ ∫ v in Set.Ioi 0, Real.exp (-(cmpNu mu gam E i * v)) *
      cmpQ lam mu gam E j kk v ∧ ∫ v in Set.Ioi 0, Real.exp (-(cmpNu mu gam E i * v)) *
      cmpQ lam mu gam E j kk v ≤ 1 / cmpNu mu gam E i := fun i kk =>
    integral_bounds' _ (hν i) _ (hqp kk).2.1 (hqp kk).2.2.1 (hqp kk).2.2.2
  have hη : 0 ≤ Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1 := by
    have : 0 ≤ ∑ l, epsQ lam mu gam E L h (N - U) l :=
      Finset.sum_nonneg fun l _ => epsQ_nonneg hlam hmu hgam hG _ l
    linarith [Real.add_one_le_exp (∑ l, epsQ lam mu gam E L h (N - U) l)]
  have hP := TN_eq lam mu gam E L h j N
  have hBle : ∑ i ∈ Finset.univ.filter (fun i => E i j), (1 - N * h * lam i / (2 * L)) *
      (cmpHalfLoad lam mu gam E i * (1 - (1 - h * cmpNu mu gam E i) ^ N)) ≤
      ∑ i ∈ Finset.univ.filter (fun i => E i j), cmpHalfLoad lam mu gam E i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := hρ0 i; have := hθN i
    have : (1 - N * h * lam i / (2 * L)) * (1 - (1 - h * cmpNu mu gam E i) ^ N) ≤ 1 := by
      nlinarith [hρ i]
    nlinarith [ha i]
  have hB0 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), (1 - N * h * lam i / (2 * L)) *
      (cmpHalfLoad lam mu gam E i * (1 - (1 - h * cmpNu mu gam E i) ^ N)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hρ i])
      (mul_nonneg (ha i) (by linarith [(hθN i).2]))
  simp only [slotDiscBound, cmpPhi]
  simp only [geomB hlam hmu hgam hh N]
  refine abstract_ineq (X := ∑ i ∈ Finset.univ.filter (fun i => E i j),
      (1 - N * h * lam i / (2 * L)) * (cmpHalfLoad lam mu gam E i *
        ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk *
          (h * ∑ m' ∈ Finset.Ico 1 U, ((1 - h * cmpNu mu gam E i) ^ m' -
            (1 - h * cmpNu mu gam E i) ^ U) * (cmpQ lam mu gam E j kk (m' * h) -
              (Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1)))))
    _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (expChord_mem _ (by linarith)).1
  · exact (expChord_mem _ (by linarith)).2
  · unfold cmpGainY
    refine Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (Finset.sum_nonneg fun kk _ => ?_)
    exact mul_nonneg (hgam kk).le (hIb i kk).1
  · exact hA
  · unfold errE
    refine Finset.sum_nonneg fun i _ => ?_
    obtain ⟨a0, a1⟩ := hG.aP_le hlam hmu hgam i
    obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
    have := pow_nonneg t0 N; have := pow_le_one₀ t0 t1 (n := N)
    have := hρ0 i; have := hθN i
    have : (1 - N * h * lam i / (2 * L)) * (1 - (1 - h * cmpNu mu gam E i) ^ N) ≤ 1 := by
      nlinarith [hρ i]
    have : aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ N) ≤ aP lam mu gam E L h i :=
      mul_le_of_le_one_right a0 (by linarith)
    nlinarith [ha i]
  · unfold errXd
    refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (ha i)
      (cmpGamma_nonneg gam E hgam i)) (add_nonneg (div_nonneg (hρ0 i) (hν i).le)
        (errW_nonneg hlam hmu hgam hG N U i (hθ i)))
  · -- h1
    rw [hP, cmpLoad_eq, two_mul, neg_add, Real.exp_add]
    apply mul_le_mul _ (TN_lower hlam hmu hgam hG j N) (Real.exp_pos _).le (Real.exp_pos _).le
    rw [Real.exp_le_exp]; linarith
  · -- h2
    rw [hP]
    calc _ ≤ Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => E i j), (1 - N * h * lam i / (2 * L)) *
          (cmpHalfLoad lam mu gam E i * (1 - (1 - h * cmpNu mu gam E i) ^ N)))) *
          Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => E i j),
            aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ N))) :=
          mul_le_mul_of_nonneg_left (TN_upper hlam hmu hgam hG j N) (Real.exp_pos _).le
      _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add, cmpLoad_eq]
          congr 1
          unfold errE
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          ring
  · -- h3
    rw [hP]
    have := TN_le_one hlam hmu hgam hG j N
    have : Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => E i j), (1 - N * h * lam i / (2 * L)) *
          (cmpHalfLoad lam mu gam E i * (1 - (1 - h * cmpNu mu gam E i) ^ N)))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have h0 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => E i j), fI lam mu gam E L h i N ^ L := by
      rw [← hP]; have := TN_lower hlam hmu hgam hG j N; rw [← hP] at this
      exact (Real.exp_pos _).le.trans this
    nlinarith
  · -- hZ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (outer_lower hlam hmu hgam hG j N U hUN i)
      (by linarith [hρ i])
  · -- hX
    unfold cmpGainY errXd
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    set ρ := 1 - N * h * lam i / (2 * L)
    have hρ' : 0 ≤ ρ := by simp only [ρ]; linarith [hρ i]
    have hρ1 : ρ ≤ 1 := by simp only [ρ]; linarith [hρ0 i]
    set eW := errW lam mu gam E L h N U i
    have heW : 0 ≤ eW := errW_nonneg hlam hmu hgam hG N U i (hθ i)
    have hW : ∀ kk, (∫ v in Set.Ioi 0, Real.exp (-(cmpNu mu gam E i * v)) *
        cmpQ lam mu gam E j kk v) - eW ≤
        h * ∑ m' ∈ Finset.Ico 1 U, ((1 - h * cmpNu mu gam E i) ^ m' -
          (1 - h * cmpNu mu gam E i) ^ U) * (cmpQ lam mu gam E j kk (m' * h) -
            (Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1)) := fun kk =>
      Wq_lower _ h _ N U (hν i) hh (hθ i) (hNh i) hUN hη _ (hqp kk).1 (hqp kk).2.1
        (hqp kk).2.2.1 (hqp kk).2.2.2
    set SI := ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk *
      ∫ v in Set.Ioi 0, Real.exp (-(cmpNu mu gam E i * v)) * cmpQ lam mu gam E j kk v
    set SW := ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk *
      (h * ∑ m' ∈ Finset.Ico 1 U, ((1 - h * cmpNu mu gam E i) ^ m' -
        (1 - h * cmpNu mu gam E i) ^ U) * (cmpQ lam mu gam E j kk (m' * h) -
          (Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1)))
    have hSW : SI - cmpGamma gam E i * eW ≤ SW := by
      simp only [SI, SW, cmpGamma, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun kk _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hW kk) (hgam kk).le
    have hSI : SI ≤ cmpGamma gam E i / cmpNu mu gam E i := by
      simp only [SI, cmpGamma, Finset.sum_div]
      refine Finset.sum_le_sum fun kk _ => ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hIb i kk).2 (hgam kk).le
    have hSI0 : 0 ≤ SI := Finset.sum_nonneg fun kk _ => mul_nonneg (hgam kk).le (hIb i kk).1
    have hΓ := cmpGamma_nonneg gam E hgam i
    have e1 : (N * h * lam i / (2 * L)) = 1 - ρ := by simp only [ρ]; ring
    rw [e1]
    have hai := ha i
    have hνi := hν i
    have : (1 - ρ) * SI ≤ (1 - ρ) * (cmpGamma gam E i / cmpNu mu gam E i) :=
      mul_le_mul_of_nonneg_left hSI (by linarith)
    have : ρ * (SI - cmpGamma gam E i * eW) ≤ ρ * SW := mul_le_mul_of_nonneg_left hSW hρ'
    have : cmpHalfLoad lam mu gam E i * (ρ * (SI - cmpGamma gam E i * eW)) ≤
        cmpHalfLoad lam mu gam E i * (ρ * SW) := mul_le_mul_of_nonneg_left this hai
    have e2 : cmpHalfLoad lam mu gam E i * cmpGamma gam E i * ((1 - ρ) / cmpNu mu gam E i + eW) =
        cmpHalfLoad lam mu gam E i * ((1 - ρ) * (cmpGamma gam E i / cmpNu mu gam E i)) +
          cmpHalfLoad lam mu gam E i * cmpGamma gam E i * eW := by
      field_simp
    rw [e2]
    have : cmpHalfLoad lam mu gam E i * ((1 - ρ) * SI) ≤
        cmpHalfLoad lam mu gam E i * ((1 - ρ) * (cmpGamma gam E i / cmpNu mu gam E i)) :=
      mul_le_mul_of_nonneg_left ‹_› hai
    have : 0 ≤ cmpHalfLoad lam mu gam E i * cmpGamma gam E i * eW * (1 - ρ) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg hai hΓ) heW) (by linarith : (0 : ℝ) ≤ 1 - ρ)
      exact this
    nlinarith

end Main

end T3B
end StationaryBipMatching

end T3Bpart2

section T3Bpart3

open MeasureTheory Finset
open scoped Classical

namespace StationaryBipMatching
namespace T3B

variable {m k : ℕ}
set_option linter.unusedSectionVars false

section Final
variable {lam mu : Fin m → ℝ} {gam : Fin k → ℝ} {E : Fin m → Fin k → Prop}
variable (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j)
variable {L : ℕ} {h : ℝ}

include hlam hmu hgam in
lemma aP_gap (hG : Good lam mu gam E L h) (i : Fin m) :
    cmpHalfLoad lam mu gam E i - aP lam mu gam E L h i ≤ cmpHalfLoad lam mu gam E i ^ 2 / L ∧
      piP lam mu gam E L h i ≤ cmpHalfLoad lam mu gam E i / L := by
  have hp := hG.p_pos hlam hmu hgam i; have hr := hG.r_pos hmu hgam i
  have hL : (0 : ℝ) < L := by have := hG.hL; exact_mod_cast this
  have e : cmpHalfLoad lam mu gam E i = L * (pI lam L h i / rI mu gam E h i) := by
    unfold cmpHalfLoad pI rI; have := hG.hh; have := cmpNu_pos mu gam E hmu hgam i; field_simp
  unfold aP piP
  rw [e]
  set p := pI lam L h i
  set r := rI mu gam E h i
  constructor
  · have e1 : (L : ℝ) * (p / r) - L * (p / (p + r)) = L * p ^ 2 / (r * (p + r)) := by
      field_simp; ring
    have e2 : ((L : ℝ) * (p / r)) ^ 2 / L = L * p ^ 2 / (r * r) := by field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  · have e3 : (L : ℝ) * (p / r) / L = p / r := by field_simp
    rw [e3]
    exact div_le_div_of_nonneg_left hp.le hr (by linarith)


noncomputable def errK (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) : ℝ :=
  8 * ∑ i, cmpHalfLoad lam mu gam E i + ∑ i, cmpHalfLoad lam mu gam E i * cmpGamma gam E i *
    (4 / cmpNu mu gam E i + 1 + 6 * (∑ l, cmpHalfLoad lam mu gam E l) / cmpNu mu gam E i)

include hlam hmu hgam in
lemma errK_nonneg : 0 ≤ errK lam mu gam E := by
  unfold errK
  have ha := fun i => halfLoad_nonneg lam mu gam E hlam hmu hgam i
  have hSA : 0 ≤ ∑ l, cmpHalfLoad lam mu gam E l := Finset.sum_nonneg fun l _ => ha l
  refine add_nonneg (mul_nonneg (by norm_num) hSA) (Finset.sum_nonneg fun i _ => ?_)
  have := cmpNu_pos mu gam E hmu hgam i
  have := cmpGamma_nonneg gam E hgam i
  have := ha i
  positivity

lemma exp_sub_one_le_two (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [abs_of_nonneg hx0] at this
  exact (le_abs_self _).trans this

include hlam hmu hgam in
lemma disc_small (δ : ℝ) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hδA : 4 * δ * ∑ i, cmpHalfLoad lam mu gam E i ≤ 1)
    (hL : 1 ≤ L) (hh : 0 < h) (N : ℕ) (hN : 8 ≤ N)
    (C1 : ∀ i, N * h * lam i / (2 * L) ≤ δ)
    (C2 : ∀ i, Real.exp (-(cmpNu mu gam E i * (N * h) / 4)) ≤ δ ∧
      N * h * Real.exp (-(cmpNu mu gam E i * (N * h) / 4)) ≤ δ)
    (C3 : ∀ i, cmpHalfLoad lam mu gam E i / L ≤ δ)
    (C4 : ∀ i, (N : ℝ) * (h * cmpNu mu gam E i) ^ 2 ≤ δ ∧ cmpNu mu gam E i * h ≤ δ) (j : Fin k) :
    slotDiscBound lam mu gam E L h N j ≤ cmpPhi lam mu gam E j + δ * errK lam mu gam E := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hNr : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hν := fun i => cmpNu_pos mu gam E hmu hgam i
  have ha := fun i => halfLoad_nonneg lam mu gam E hlam hmu hgam i
  set SA := ∑ i, cmpHalfLoad lam mu gam E i
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun l _ => ha l
  have hG : Good lam mu gam E L h := by
    refine ⟨hL, hh, fun i => ?_⟩
    unfold pI rI
    have h1 : h * lam i / (2 * L) ≤ N * h * lam i / (2 * L) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := hlam i
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ N - 1) (mul_pos hh this).le
      nlinarith
    have := C1 i; have := (C4 i).2
    nlinarith
  set U := N / 2 with hUdef
  have hUN : U ≤ N := Nat.div_le_self N 2
  have hU1 : (N : ℝ) ≤ 4 * ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N / 2 - 1))
  have hU2 : (N : ℝ) ≤ 4 * ((N - U : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N - N / 2))
  have hU3 : (N : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N / 2))
  have hU4 : (U : ℝ) ≤ N := by exact_mod_cast hUN
  have hθ : ∀ i, h * cmpNu mu gam E i ≤ 1 := fun i => by have := (C4 i).2; nlinarith
  have hNh : ∀ i, (N : ℝ) * (h * cmpNu mu gam E i) ^ 2 ≤ 1 := fun i => by linarith [(C4 i).1]
  have hρ : ∀ i, N * h * lam i / (2 * L) ≤ 1 := fun i => by linarith [C1 i]
  have hb := disc_bound hlam hmu hgam hG N U hUN hθ hNh hρ j
  have hdec : ∀ i (n : ℕ), (N : ℝ) ≤ 4 * n → Real.exp (-(cmpNu mu gam E i * (n * h))) ≤ δ := by
    intro i n hn
    refine le_trans ?_ (C2 i).1
    rw [Real.exp_le_exp]
    have hνh : 0 ≤ cmpNu mu gam E i * h := (mul_pos (hν i) hh).le
    have := mul_le_mul_of_nonneg_left hn hνh
    nlinarith
  have hθpow : ∀ i (n : ℕ), (1 - h * cmpNu mu gam E i) ^ n ≤ Real.exp (-(cmpNu mu gam E i * (n * h))) := by
    intro i n
    have h0 : 0 ≤ 1 - h * cmpNu mu gam E i := by linarith [hθ i]
    calc (1 - h * cmpNu mu gam E i) ^ n ≤ Real.exp (-(h * cmpNu mu gam E i)) ^ n :=
          pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) n
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have hgap := fun i => aP_gap hlam hmu hgam hG i
  have haδ : ∀ i, cmpHalfLoad lam mu gam E i ^ 2 / L ≤ cmpHalfLoad lam mu gam E i * δ := by
    intro i
    rw [pow_two, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (C3 i) (ha i)
  have heps : ∀ i, epsQ lam mu gam E L h (N - U) i ≤ 3 * δ * cmpHalfLoad lam mu gam E i := by
    intro i
    unfold epsQ
    have t1 := (hgap i).1; have t2 := haδ i
    have t3 : thP lam mu gam E L h i ^ (N - U) ≤ δ :=
      (thP_pow_le_exp hlam hmu hgam hG i (N - U)).trans (hdec i (N - U) hU2)
    have t4 : cmpHalfLoad lam mu gam E i * thP lam mu gam E L h i ^ (N - U) ≤
        cmpHalfLoad lam mu gam E i * δ := mul_le_mul_of_nonneg_left t3 (ha i)
    have t5 : cmpHalfLoad lam mu gam E i * piP lam mu gam E L h i ≤
        cmpHalfLoad lam mu gam E i * δ :=
      mul_le_mul_of_nonneg_left ((hgap i).2.trans (C3 i)) (ha i)
    nlinarith
  have hepsS : ∑ i, epsQ lam mu gam E L h (N - U) i ≤ 3 * δ * SA := by
    calc _ ≤ ∑ i, 3 * δ * cmpHalfLoad lam mu gam E i := Finset.sum_le_sum fun i _ => heps i
      _ = _ := by rw [← Finset.mul_sum]
  have hepsS0 : 0 ≤ ∑ i, epsQ lam mu gam E L h (N - U) i :=
    Finset.sum_nonneg fun l _ => epsQ_nonneg hlam hmu hgam hG _ l
  have hη : Real.exp (∑ i, epsQ lam mu gam E L h (N - U) i) - 1 ≤ 6 * δ * SA := by
    have := exp_sub_one_le_two _ hepsS0 (by nlinarith)
    linarith
  have hE : errE lam mu gam E L h N j ≤ 4 * δ * SA := by
    unfold errE
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), 4 * δ * cmpHalfLoad lam mu gam E i := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨a0, a1⟩ := hG.aP_le hlam hmu hgam i
          obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
          have s1 : (1 - h * cmpNu mu gam E i) ^ N ≤ δ :=
            (hθpow i N).trans (hdec i N (by linarith))
          have s0 : 0 ≤ (1 - h * cmpNu mu gam E i) ^ N := pow_nonneg (by linarith [hθ i]) N
          have s2 : thP lam mu gam E L h i ^ N ≤ δ :=
            (thP_pow_le_exp hlam hmu hgam hG i N).trans (hdec i N (by linarith))
          have s3 := pow_nonneg t0 N
          have hρ0 : 0 ≤ N * h * lam i / (2 * L) := by have := hlam i; positivity
          have e1 : cmpHalfLoad lam mu gam E i - (1 - N * h * lam i / (2 * L)) *
              (cmpHalfLoad lam mu gam E i * (1 - (1 - h * cmpNu mu gam E i) ^ N)) =
              cmpHalfLoad lam mu gam E i * (N * h * lam i / (2 * L)) +
                (1 - N * h * lam i / (2 * L)) * (cmpHalfLoad lam mu gam E i *
                  (1 - h * cmpNu mu gam E i) ^ N) := by ring
          have e2 : cmpHalfLoad lam mu gam E i - aP lam mu gam E L h i *
              (1 - thP lam mu gam E L h i ^ N) = (cmpHalfLoad lam mu gam E i -
                aP lam mu gam E L h i) + aP lam mu gam E L h i * thP lam mu gam E L h i ^ N := by
            ring
          rw [e1, e2]
          have u1 : cmpHalfLoad lam mu gam E i * (N * h * lam i / (2 * L)) ≤
              cmpHalfLoad lam mu gam E i * δ := mul_le_mul_of_nonneg_left (C1 i) (ha i)
          have u2 : (1 - N * h * lam i / (2 * L)) * (cmpHalfLoad lam mu gam E i *
              (1 - h * cmpNu mu gam E i) ^ N) ≤ cmpHalfLoad lam mu gam E i * δ := by
            have : cmpHalfLoad lam mu gam E i * (1 - h * cmpNu mu gam E i) ^ N ≤
                cmpHalfLoad lam mu gam E i * δ := mul_le_mul_of_nonneg_left s1 (ha i)
            have : 0 ≤ cmpHalfLoad lam mu gam E i * (1 - h * cmpNu mu gam E i) ^ N :=
              mul_nonneg (ha i) s0
            nlinarith
          have u3 : aP lam mu gam E L h i * thP lam mu gam E L h i ^ N ≤
              cmpHalfLoad lam mu gam E i * δ := mul_le_mul a1 s2 s3 (ha i)
          have u4 := (hgap i).1.trans (haδ i)
          nlinarith
      _ ≤ ∑ i, 4 * δ * cmpHalfLoad lam mu gam E i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => by have := ha i; positivity
      _ = 4 * δ * SA := by rw [← Finset.mul_sum]
  have hE0 : 0 ≤ errE lam mu gam E L h N j := by
    unfold errE
    refine Finset.sum_nonneg fun i _ => ?_
    obtain ⟨a0, a1⟩ := hG.aP_le hlam hmu hgam i
    obtain ⟨t0, t1⟩ := hG.thP_mem hlam hmu hgam i
    have := pow_nonneg t0 N; have := pow_le_one₀ t0 t1 (n := N)
    have hρ0 : 0 ≤ N * h * lam i / (2 * L) := by have := hlam i; positivity
    have s0 : 0 ≤ (1 - h * cmpNu mu gam E i) ^ N := pow_nonneg (by linarith [hθ i]) N
    have s1 : (1 - h * cmpNu mu gam E i) ^ N ≤ 1 :=
      pow_le_one₀ (by linarith [hθ i]) (by have := mul_pos hh (hν i); linarith)
    have : (1 - N * h * lam i / (2 * L)) * (1 - (1 - h * cmpNu mu gam E i) ^ N) ≤ 1 := by
      nlinarith [hρ i]
    have : aP lam mu gam E L h i * (1 - thP lam mu gam E L h i ^ N) ≤ aP lam mu gam E L h i :=
      mul_le_of_le_one_right a0 (by linarith)
    nlinarith [ha i]
  have hEexp : Real.exp (errE lam mu gam E L h N j) - 1 ≤ 8 * δ * SA := by
    have := exp_sub_one_le_two _ hE0 (by linarith)
    linarith
  have hX : errXd lam mu gam E L h N U j ≤ δ * ∑ i, cmpHalfLoad lam mu gam E i *
      cmpGamma gam E i * (4 / cmpNu mu gam E i + 1 + 6 * SA / cmpNu mu gam E i) := by
    unfold errXd
    rw [Finset.mul_sum]
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), δ * (cmpHalfLoad lam mu gam E i *
          cmpGamma gam E i * (4 / cmpNu mu gam E i + 1 + 6 * SA / cmpNu mu gam E i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hνi := hν i
          have hΓ := cmpGamma_nonneg gam E hgam i
          have w1 : ((N : ℝ) * (h * cmpNu mu gam E i) ^ 2 + cmpNu mu gam E i * h) /
              cmpNu mu gam E i ≤ 2 * δ / cmpNu mu gam E i := by
            apply div_le_div_of_nonneg_right _ hνi.le; linarith [(C4 i).1, (C4 i).2]
          have w2 : Real.exp (-(cmpNu mu gam E i * (((U - 1 : ℕ) : ℝ) * h))) / cmpNu mu gam E i ≤
              δ / cmpNu mu gam E i :=
            div_le_div_of_nonneg_right (hdec i (U - 1) hU1) hνi.le
          have w3 : (U : ℝ) * h * (1 - h * cmpNu mu gam E i) ^ U ≤ δ := by
            have s1 := hθpow i U
            have s2 : Real.exp (-(cmpNu mu gam E i * (U * h))) ≤
                Real.exp (-(cmpNu mu gam E i * (N * h) / 4)) := by
              rw [Real.exp_le_exp]
              have hνh : 0 ≤ cmpNu mu gam E i * h := (mul_pos hνi hh).le
              have := mul_le_mul_of_nonneg_left hU3 hνh
              nlinarith
            have s0 : 0 ≤ (1 - h * cmpNu mu gam E i) ^ U := pow_nonneg (by linarith [hθ i]) U
            calc (U : ℝ) * h * (1 - h * cmpNu mu gam E i) ^ U ≤
                N * h * Real.exp (-(cmpNu mu gam E i * (N * h) / 4)) := by
                  apply mul_le_mul (mul_le_mul_of_nonneg_right hU4 hh.le) (s1.trans s2) s0
                  positivity
              _ ≤ δ := (C2 i).2
          have w4 : (Real.exp (∑ l, epsQ lam mu gam E L h (N - U) l) - 1) / cmpNu mu gam E i ≤
              6 * δ * SA / cmpNu mu gam E i := div_le_div_of_nonneg_right hη hνi.le
          have w5 : (N * h * lam i / (2 * L)) / cmpNu mu gam E i ≤ δ / cmpNu mu gam E i :=
            div_le_div_of_nonneg_right (C1 i) hνi.le
          have hsum : (N * h * lam i / (2 * L)) / cmpNu mu gam E i + errW lam mu gam E L h N U i ≤
              δ * (4 / cmpNu mu gam E i + 1 + 6 * SA / cmpNu mu gam E i) := by
            unfold errW
            have e : δ * (4 / cmpNu mu gam E i + 1 + 6 * SA / cmpNu mu gam E i) =
                δ / cmpNu mu gam E i + 2 * δ / cmpNu mu gam E i + δ / cmpNu mu gam E i + δ +
                  6 * δ * SA / cmpNu mu gam E i := by field_simp; ring
            rw [e]; linarith
          have := mul_le_mul_of_nonneg_left hsum (mul_nonneg (ha i) hΓ)
          linarith
      _ ≤ ∑ i, δ * (cmpHalfLoad lam mu gam E i *
          cmpGamma gam E i * (4 / cmpNu mu gam E i + 1 + 6 * SA / cmpNu mu gam E i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
            have := hν i; have := cmpGamma_nonneg gam E hgam i; have := ha i; positivity
  have hK : δ * errK lam mu gam E = 8 * δ * SA + δ * ∑ i, cmpHalfLoad lam mu gam E i *
      cmpGamma gam E i * (4 / cmpNu mu gam E i + 1 + 6 * SA / cmpNu mu gam E i) := by
    unfold errK; ring
  rw [hK]
  linarith

include hlam hmu hgam in
lemma choose_S (δ : ℝ) (hδ : 0 < δ) : ∃ S : ℝ, 0 < S ∧ ∀ i : Fin m,
    Real.exp (-(cmpNu mu gam E i * S / 4)) ≤ δ ∧ S * Real.exp (-(cmpNu mu gam E i * S / 4)) ≤ δ := by
  have hν := fun i => cmpNu_pos mu gam E hmu hgam i
  set d : Fin m → ℝ := fun i => δ * min 1 (cmpNu mu gam E i / 8)
  have hd : ∀ i, 0 < d i := fun i => by
    have := hν i; simp only [d]; apply mul_pos hδ; apply lt_min one_pos; positivity
  have hsum0 : 0 ≤ ∑ i, 8 * |Real.log (d i)| / cmpNu mu gam E i :=
    Finset.sum_nonneg fun l _ => div_nonneg (by positivity) (hν l).le
  refine ⟨1 + ∑ i, 8 * |Real.log (d i)| / cmpNu mu gam E i, by linarith, fun i => ?_⟩
  set S := 1 + ∑ i, 8 * |Real.log (d i)| / cmpNu mu gam E i
  have hS : 8 * |Real.log (d i)| / cmpNu mu gam E i ≤ S := by
    have : 8 * |Real.log (d i)| / cmpNu mu gam E i ≤ ∑ l, 8 * |Real.log (d l)| / cmpNu mu gam E l :=
      Finset.single_le_sum (f := fun l => 8 * |Real.log (d l)| / cmpNu mu gam E l)
        (fun l _ => by have := hν l; positivity) (Finset.mem_univ i)
    simp only [S]; linarith
  have hS0 : 0 < S := by simp only [S]; linarith
  have hνi := hν i
  have h1 : Real.exp (-(cmpNu mu gam E i * S / 8)) ≤ d i := by
    rw [← Real.exp_log (hd i), Real.exp_le_exp]
    have : |Real.log (d i)| ≤ cmpNu mu gam E i * S / 8 := by
      rw [div_le_iff₀ hνi] at hS; linarith
    linarith [neg_abs_le (Real.log (d i))]
  have hdδ : d i ≤ δ := by simp only [d]; exact mul_le_of_le_one_right hδ.le (min_le_left _ _)
  have hdν : d i ≤ δ * (cmpNu mu gam E i / 8) := by
    simp only [d]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hδ.le
  have e4 : Real.exp (-(cmpNu mu gam E i * S / 4)) =
      Real.exp (-(cmpNu mu gam E i * S / 8)) * Real.exp (-(cmpNu mu gam E i * S / 8)) := by
    rw [← Real.exp_add]; ring_nf
  have h8 : Real.exp (-(cmpNu mu gam E i * S / 8)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := mul_pos hνi hS0; linarith
  have hSe : S * Real.exp (-(cmpNu mu gam E i * S / 8)) ≤ 8 / cmpNu mu gam E i := by
    have := Real.add_one_le_exp (cmpNu mu gam E i * S / 8)
    have hx : cmpNu mu gam E i * S / 8 ≤ Real.exp (cmpNu mu gam E i * S / 8) := by linarith
    have e : Real.exp (-(cmpNu mu gam E i * S / 8)) * Real.exp (cmpNu mu gam E i * S / 8) = 1 := by
      rw [← Real.exp_add]; simp
    rw [le_div_iff₀ hνi]
    nlinarith [Real.exp_pos (-(cmpNu mu gam E i * S / 8))]
  constructor
  · rw [e4]
    calc _ ≤ Real.exp (-(cmpNu mu gam E i * S / 8)) * 1 :=
          mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
      _ ≤ δ := by rw [mul_one]; exact h1.trans hdδ
  · rw [e4, ← mul_assoc]
    calc S * Real.exp (-(cmpNu mu gam E i * S / 8)) * Real.exp (-(cmpNu mu gam E i * S / 8))
        ≤ 8 / cmpNu mu gam E i * (δ * (cmpNu mu gam E i / 8)) :=
          mul_le_mul hSe (h1.trans hdν) (Real.exp_pos _).le (by positivity)
      _ = δ := by field_simp

include hlam hmu hgam in
theorem limit_main (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (S : ℝ) (N₀ : ℕ), 1 ≤ L ∧ 0 < S ∧ ∀ N : ℕ, N₀ ≤ N →
      0 < (N : ℝ) ∧ (∀ i, S / N * cmpNu mu gam E i ≤ 1) ∧
      (∀ i, ((N : ℝ) + 1) * (S / N) * lam i ≤ 2 * L) ∧
      ∀ j, slotDiscBound lam mu gam E L (S / N) N j ≤ cmpPhi lam mu gam E j + ε := by
  have hν := fun i => cmpNu_pos mu gam E hmu hgam i
  have ha := fun i => halfLoad_nonneg lam mu gam E hlam hmu hgam i
  set SA := ∑ i, cmpHalfLoad lam mu gam E i
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun l _ => ha l
  set K := errK lam mu gam E
  have hK : 0 ≤ K := errK_nonneg hlam hmu hgam
  set δ := min (1 / 2) (min (1 / (4 * SA + 1)) (ε / (K + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδA : 4 * δ * SA ≤ 1 := by
    have h1 : δ ≤ 1 / (4 * SA + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have : 4 * SA * δ ≤ 4 * SA * (1 / (4 * SA + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 4 * SA * (1 / (4 * SA + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have hδK : δ * K ≤ ε := by
    have h1 : δ ≤ ε / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc δ * K ≤ ε / (K + 1) * K := mul_le_mul_of_nonneg_right h1 hK
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨S, hS0, hSdec⟩ := choose_S hlam hmu hgam (E := E) δ hδ0
  set L : ℕ := ⌈∑ i, (S * lam i / (2 * δ) + cmpHalfLoad lam mu gam E i / δ)⌉₊ + 1
  have hLge : ∀ i, S * lam i / (2 * δ) + cmpHalfLoad lam mu gam E i / δ ≤ (L : ℝ) := by
    intro i
    have h1 : S * lam i / (2 * δ) + cmpHalfLoad lam mu gam E i / δ ≤
        ∑ l, (S * lam l / (2 * δ) + cmpHalfLoad lam mu gam E l / δ) :=
      Finset.single_le_sum (f := fun l => S * lam l / (2 * δ) + cmpHalfLoad lam mu gam E l / δ)
        (fun l _ => by have := hlam l; have := ha l; positivity) (Finset.mem_univ i)
    have h2 := Nat.le_ceil (∑ l, (S * lam l / (2 * δ) + cmpHalfLoad lam mu gam E l / δ))
    have e : (L : ℝ) = (⌈∑ l, (S * lam l / (2 * δ) + cmpHalfLoad lam mu gam E l / δ)⌉₊ : ℝ) + 1 := by
      simp only [L]; push_cast; ring
    rw [e]; linarith
  have hL1 : 1 ≤ L := by simp only [L]; omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have C1' : ∀ i, S * lam i / (2 * L) ≤ δ := by
    intro i
    have := hLge i; have := ha i; have := hlam i
    have h1 : S * lam i / (2 * δ) ≤ L := by have := div_nonneg (ha i) hδ0.le; linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have C3 : ∀ i, cmpHalfLoad lam mu gam E i / L ≤ δ := by
    intro i
    have := hLge i
    have h1 : cmpHalfLoad lam mu gam E i / δ ≤ L := by
      have := div_nonneg (mul_nonneg hS0.le (hlam i).le) (by positivity : (0 : ℝ) ≤ 2 * δ)
      linarith
    rw [div_le_iff₀ hLpos]
    rw [div_le_iff₀ hδ0] at h1
    linarith
  set N₀ : ℕ := ⌈∑ i, (S ^ 2 * cmpNu mu gam E i ^ 2 / δ + cmpNu mu gam E i * S / δ)⌉₊ + 8
  refine ⟨L, S, N₀, hL1, hS0, fun N hN => ?_⟩
  have hN8 : 8 ≤ N := by simp only [N₀] at hN; omega
  have hN8r : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hNr : (0 : ℝ) < N := by linarith
  have hNge : ∀ i, S ^ 2 * cmpNu mu gam E i ^ 2 / δ + cmpNu mu gam E i * S / δ ≤ (N : ℝ) := by
    intro i
    have h1 : S ^ 2 * cmpNu mu gam E i ^ 2 / δ + cmpNu mu gam E i * S / δ ≤
        ∑ l, (S ^ 2 * cmpNu mu gam E l ^ 2 / δ + cmpNu mu gam E l * S / δ) :=
      Finset.single_le_sum (f := fun l => S ^ 2 * cmpNu mu gam E l ^ 2 / δ + cmpNu mu gam E l * S / δ)
        (fun l _ => by have := hν l; positivity) (Finset.mem_univ i)
    have h2 := Nat.le_ceil (∑ l, (S ^ 2 * cmpNu mu gam E l ^ 2 / δ + cmpNu mu gam E l * S / δ))
    have h3 : ((N₀ : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    simp only [N₀] at h3; push_cast at h3; linarith
  have hNS : (N : ℝ) * (S / N) = S := by field_simp
  have C4 : ∀ i, (N : ℝ) * (S / N * cmpNu mu gam E i) ^ 2 ≤ δ ∧ cmpNu mu gam E i * (S / N) ≤ δ := by
    intro i
    have h := hNge i
    have hνi := hν i
    have a1 : S ^ 2 * cmpNu mu gam E i ^ 2 / δ ≤ N := by
      have := div_nonneg (mul_nonneg hνi.le hS0.le) hδ0.le; linarith
    have a2 : cmpNu mu gam E i * S / δ ≤ N := by
      have := div_nonneg (mul_nonneg (sq_nonneg S) (sq_nonneg (cmpNu mu gam E i))) hδ0.le; linarith
    rw [div_le_iff₀ hδ0] at a1 a2
    constructor
    · have e : (N : ℝ) * (S / N * cmpNu mu gam E i) ^ 2 = S ^ 2 * cmpNu mu gam E i ^ 2 / N := by
        field_simp
      rw [e, div_le_iff₀ hNr]; linarith
    · have e : cmpNu mu gam E i * (S / N) = cmpNu mu gam E i * S / N := by ring
      rw [e, div_le_iff₀ hNr]; linarith
  refine ⟨hNr, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · have := (C4 i).2; rw [mul_comm]; linarith
  · have h1 := C1' i
    have h2 : S * lam i ≤ L := by
      rw [div_le_iff₀ (by positivity)] at h1; nlinarith
    have h3 : ((N : ℝ) + 1) * (S / N) ≤ 2 * S := by
      rw [show ((N : ℝ) + 1) * (S / N) = S + S / N by field_simp]
      have : S / N ≤ S := div_le_self hS0.le (by linarith)
      linarith
    have := hlam i
    nlinarith
  · have hh : 0 < S / N := by positivity
    have C1 : ∀ i, (N : ℝ) * (S / N) * lam i / (2 * L) ≤ δ := fun i => by rw [hNS]; exact C1' i
    have C2 : ∀ i, Real.exp (-(cmpNu mu gam E i * ((N : ℝ) * (S / N)) / 4)) ≤ δ ∧
        (N : ℝ) * (S / N) * Real.exp (-(cmpNu mu gam E i * ((N : ℝ) * (S / N)) / 4)) ≤ δ :=
      fun i => by rw [hNS]; exact hSdec i
    have C4' : ∀ i, (N : ℝ) * (S / N * cmpNu mu gam E i) ^ 2 ≤ δ ∧
        cmpNu mu gam E i * (S / N) ≤ δ := C4
    have := disc_small hlam hmu hgam δ hδ0 hδ2 hδA hL1 hh N hN8 C1 C2 C3 C4' j
    linarith

end Final

end T3B
end StationaryBipMatching

end T3Bpart3

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

theorem solution {m k : ℕ} (lam mu : Fin m → ℝ) (gam : Fin k → ℝ)
    (E : Fin m → Fin k → Prop) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (hgam : ∀ j, 0 < gam j) (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (S : ℝ) (N₀ : ℕ), 1 ≤ L ∧ 0 < S ∧ ∀ N : ℕ, N₀ ≤ N →
      0 < (N : ℝ) ∧ (∀ i, S / N * StationaryBipMatching.cmpNu mu gam E i ≤ 1) ∧
      (∀ i, ((N : ℝ) + 1) * (S / N) * lam i ≤ 2 * L) ∧
      ∀ j, StationaryBipMatching.slotDiscBound lam mu gam E L (S / N) N j ≤
        StationaryBipMatching.cmpPhi lam mu gam E j + ε :=
  StationaryBipMatching.T3B.limit_main hlam hmu hgam ε hε
