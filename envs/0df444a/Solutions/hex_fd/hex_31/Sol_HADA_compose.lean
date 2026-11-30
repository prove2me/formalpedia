-- Prove2me | solution 1 for HADA.compose
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:23:47.110504+00:00
-- url     : https://prove2.me/submissions/bd4ce8f6-2783-41f7-aa91-ada32ceebf8e

import Mathlib
set_option autoImplicit false
namespace HADA
section CompHelpers
open Real MeasureTheory ProbabilityTheory
lemma comp_tanh_le {ε0 : ℝ} (h : 0 ≤ ε0) : (exp ε0 - 1) / (exp ε0 + 1) ≤ ε0 / 2 := by
  set a := exp ε0 with ha
  have ha1 : 1 ≤ a := by rw [ha]; exact one_le_exp h
  set x := (a - 1) / (a + 1) with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hs := hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have hle := le_hasSum hs 0 (fun j _ => by positivity)
  have hlog : log (1 + x) - log (1 - x) = ε0 := by
    have h1 : 1 + x = 2 * a / (a + 1) := by rw [hx]; field_simp; ring
    have h2 : 1 - x = 2 / (a + 1) := by rw [hx]; field_simp; ring
    rw [← log_div (by rw [h1]; positivity) (by rw [h2]; positivity), h1, h2]
    have : 2 * a / (a + 1) / (2 / (a + 1)) = a := by field_simp
    rw [this, ha, log_exp]
  rw [hlog] at hle
  simp at hle
  linarith
lemma comp_hoeff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    p * exp θ + (1 - p) * exp (-θ) ≤ exp (θ * (2 * p - 1) + θ ^ 2 / 2) := by
  let μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal (1 - p) • Measure.dirac false
  have hint : ∀ g : Bool → ℝ, ∫ b, g b ∂μ = p * g true + (1 - p) * g false := by
    intro g
    rw [integral_add_measure ((Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top)
      ((Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith)]
    simp
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]; simp⟩
  let X : Bool → ℝ := fun b => if b then 1 else -1
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := -1) (b := 1)
    (Measurable.of_discrete).aemeasurable
    (ae_of_all _ (by intro b; cases b <;> simp [X]))).mgf_le θ
  have hmean : ∫ b, X b ∂μ = 2 * p - 1 := by rw [hint]; simp [X]; ring
  unfold mgf at h
  rw [hint, hmean] at h
  have hc : ((‖(1:ℝ) - -1‖₊ / 2) ^ 2 : NNReal) = 1 := by
    have : ‖(1:ℝ) - -1‖₊ = 2 := by
      rw [show (1:ℝ) - -1 = 2 by norm_num]; ext; simp
    rw [this]; norm_num
  rw [hc] at h
  simp only [X, if_true, Bool.false_eq_true, if_false, NNReal.coe_one, one_mul] at h
  have e1 : exp (θ * (1 - (2 * p - 1))) = exp θ * exp (-(θ * (2 * p - 1))) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (θ * (-1 - (2 * p - 1))) = exp (-θ) * exp (-(θ * (2 * p - 1))) := by
    rw [← exp_add]; ring_nf
  rw [e1, e2] at h
  have hpos : 0 < exp (-(θ * (2 * p - 1))) := exp_pos _
  have : (p * exp θ + (1 - p) * exp (-θ)) * exp (-(θ * (2 * p - 1))) ≤ exp (θ ^ 2 / 2) := by
    nlinarith [h]
  have h3 : exp (θ * (2 * p - 1)) * exp (-(θ * (2 * p - 1))) = 1 := by rw [← exp_add]; simp
  calc p * exp θ + (1 - p) * exp (-θ)
      = (p * exp θ + (1 - p) * exp (-θ)) * exp (-(θ * (2 * p - 1))) * exp (θ * (2 * p - 1)) := by
        rw [mul_assoc, mul_comm (exp (-(θ * (2 * p - 1)))), h3, mul_one]
    _ ≤ exp (θ ^ 2 / 2) * exp (θ * (2 * p - 1)) :=
        mul_le_mul_of_nonneg_right this (exp_pos _).le
    _ = exp (θ * (2 * p - 1) + θ ^ 2 / 2) := by rw [← exp_add]; ring_nf
noncomputable def comp_r {C : Type} [DecidableEq C] (R : Finset C) (a : ℝ) (c : C) (β b : Bool) : ℝ :=
  if c ∈ R then (if b = β then a else 1) / (1 + a) else (if b = false then 1 else 0)
def comp_sg (b : Bool) : ℝ := if b then -1 else 1
lemma comp_r_nonneg {C : Type} [DecidableEq C] (R : Finset C) {a : ℝ} (ha : 0 ≤ a) (c : C)
    (β b : Bool) : 0 ≤ comp_r R a c β b := by
  unfold comp_r; split_ifs <;> positivity
lemma comp_rr_ratio {C : Type} [Fintype C] [DecidableEq C] (R : Finset C) (ε0 : ℝ)
    (y : C → Bool) :
    ∏ c, comp_r R (exp ε0) c true (y c) =
      (∏ c, comp_r R (exp ε0) c false (y c)) * exp (-ε0 * ∑ c ∈ R, comp_sg (y c)) := by
  have hw : ∀ c, comp_r R (exp ε0) c true (y c) = comp_r R (exp ε0) c false (y c) *
      (if c ∈ R then exp (-ε0 * comp_sg (y c)) else 1) := by
    intro c
    have hpos : 0 < 1 + exp ε0 := by positivity
    unfold comp_r comp_sg
    by_cases hc : c ∈ R
    · simp only [hc, if_true]
      cases y c
      · simp only [Bool.false_eq_true, if_false, if_true]
        rw [show -ε0 * (1:ℝ) = -ε0 by ring, Real.exp_neg]
        field_simp
      · simp only [if_true, Bool.true_eq_false, if_false]
        rw [show -ε0 * (-1:ℝ) = ε0 by ring]
        field_simp
    · simp [hc]
  rw [Finset.prod_congr rfl (fun c _ => hw c), Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    Finset.mul_sum, Real.exp_sum]
lemma comp_rr_mgf {C : Type} [Fintype C] [DecidableEq C] (R : Finset C) (a θ : ℝ) :
    ∑ y : C → Bool, (∏ c, comp_r R a c false (y c)) * exp (θ * ∑ c ∈ R, comp_sg (y c)) =
      ((a * exp θ + exp (-θ)) / (1 + a)) ^ R.card := by
  have h1 : ∀ y : C → Bool, (∏ c, comp_r R a c false (y c)) * exp (θ * ∑ c ∈ R, comp_sg (y c)) =
      ∏ c, (comp_r R a c false (y c) * (if c ∈ R then exp (θ * comp_sg (y c)) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun c b => comp_r R a c false b *
    (if c ∈ R then exp (θ * comp_sg b) else 1))]
  have h2 : ∀ c, ∑ b : Bool, comp_r R a c false b * (if c ∈ R then exp (θ * comp_sg b) else 1) =
      if c ∈ R then (a * exp θ + exp (-θ)) / (1 + a) else 1 := by
    intro c
    unfold comp_r comp_sg
    by_cases hc : c ∈ R
    · simp only [hc, if_true, Fintype.sum_bool, Bool.true_eq_false, if_false, Bool.false_eq_true]
      rw [show θ * (-1:ℝ) = -θ by ring, mul_one]; ring
    · simp [hc]
  simp_rw [h2]
  rw [Fintype.prod_ite_mem, Finset.prod_const]
lemma comp_rr_tail {C : Type} [Fintype C] [DecidableEq C] (R : Finset C) (ε0 ε δ : ℝ)
    (hε0 : 0 < ε0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : ε0 * Real.sqrt (2 * R.card * Real.log (1 / δ)) + R.card * ε0 ^ 2 / 2 ≤ ε) :
    ∑ y : C → Bool, max ((∏ c, comp_r R (exp ε0) c false (y c)) -
      exp ε * ∏ c, comp_r R (exp ε0) c true (y c)) 0 ≤ δ := by
  set a := exp ε0 with ha
  have ha0 : 0 < a := exp_pos _
  set m : ℕ := R.card with hm
  set L := Real.log (1 / δ) with hL
  have hL0 : 0 < L := by rw [hL]; exact Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hRR0 : ∀ y : C → Bool, 0 ≤ ∏ c, comp_r R a c false (y c) :=
    fun y => Finset.prod_nonneg fun c _ => comp_r_nonneg R ha0.le c _ _
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · 
    have hε' : 0 ≤ ε := by rw [hm0] at hε; simpa using hε
    have : ∀ y : C → Bool, max ((∏ c, comp_r R a c false (y c)) -
        exp ε * ∏ c, comp_r R a c true (y c)) 0 = 0 := by
      intro y
      have hR : R = ∅ := Finset.card_eq_zero.mp hm0
      rw [ha, comp_rr_ratio, show ∑ c ∈ R, comp_sg (y c) = 0 by simp [hR]]
      simp only [mul_zero, Real.exp_zero, mul_one]
      apply max_eq_right
      have := hRR0 y
      nlinarith [Real.one_le_exp hε']
    simp [this, hδ0.le]
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    set θ := Real.sqrt (2 * m * L) / m with hθ
    set lam := θ / ε0 with hlam
    have hθ0 : 0 ≤ θ := by positivity
    have hlam0 : 0 ≤ lam := by positivity
    have hpt : ∀ y : C → Bool, max ((∏ c, comp_r R a c false (y c)) -
        exp ε * ∏ c, comp_r R a c true (y c)) 0 ≤
        exp (-lam * ε) * ((∏ c, comp_r R a c false (y c)) * exp (θ * ∑ c ∈ R, comp_sg (y c))) := by
      intro y
      rw [ha, comp_rr_ratio, ← ha]
      set Q := ∏ c, comp_r R a c false (y c)
      set S := ∑ c ∈ R, comp_sg (y c)
      have hQ := hRR0 y
      have key : max (1 - exp (ε - ε0 * S)) 0 ≤ exp (-lam * (ε - ε0 * S)) := by
        rcases le_or_gt 0 (ε - ε0 * S) with h | h
        · rw [max_eq_right (by linarith [Real.one_le_exp h])]; exact (exp_pos _).le
        · apply max_le _ (exp_pos _).le
          have : 0 ≤ -lam * (ε - ε0 * S) := by nlinarith
          linarith [Real.one_le_exp this, exp_pos (ε - ε0 * S)]
      have e1 : Q - exp ε * (Q * exp (-ε0 * S)) = Q * (1 - exp (ε - ε0 * S)) := by
        rw [show ε - ε0 * S = ε + -ε0 * S by ring, Real.exp_add]; ring
      have e2 : exp (-lam * ε) * (Q * exp (θ * S)) = Q * exp (-lam * (ε - ε0 * S)) := by
        rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; rw [hlam]; field_simp; ring
      rw [e1, e2]
      calc max (Q * (1 - exp (ε - ε0 * S))) 0 = Q * max (1 - exp (ε - ε0 * S)) 0 := by
            rw [mul_max_of_nonneg _ _ hQ, mul_zero]
        _ ≤ Q * exp (-lam * (ε - ε0 * S)) := mul_le_mul_of_nonneg_left key hQ
    calc ∑ y : C → Bool, max ((∏ c, comp_r R a c false (y c)) -
          exp ε * ∏ c, comp_r R a c true (y c)) 0
        ≤ ∑ y : C → Bool, exp (-lam * ε) * ((∏ c, comp_r R a c false (y c)) *
            exp (θ * ∑ c ∈ R, comp_sg (y c))) := Finset.sum_le_sum fun y _ => hpt y
      _ = exp (-lam * ε) * ((a * exp θ + exp (-θ)) / (1 + a)) ^ m := by
          rw [← Finset.mul_sum, comp_rr_mgf]
      _ ≤ exp (-lam * ε) * (exp (θ * (ε0 / 2) + θ ^ 2 / 2)) ^ m := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (exp_pos _).le
          · have hp0 : 0 ≤ a / (1 + a) := by positivity
            have hp1 : a / (1 + a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            have h := comp_hoeff hp0 hp1 θ
            have e : (a * exp θ + exp (-θ)) / (1 + a) =
                a / (1 + a) * exp θ + (1 - a / (1 + a)) * exp (-θ) := by field_simp; ring
            rw [e]
            refine h.trans (Real.exp_le_exp.mpr ?_)
            have ht : 2 * (a / (1 + a)) - 1 ≤ ε0 / 2 := by
              have := comp_tanh_le hε0.le
              rw [← ha] at this
              have e3 : 2 * (a / (1 + a)) - 1 = (a - 1) / (a + 1) := by field_simp; ring
              rw [e3]; exact this
            nlinarith
      _ = exp (-lam * ε + m * (θ * (ε0 / 2) + θ ^ 2 / 2)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ exp (-L) := by
          apply Real.exp_le_exp.mpr
          have hsq : Real.sqrt (2 * m * L) ^ 2 = 2 * m * L := Real.sq_sqrt (by positivity)
          have h1 : -lam * ε ≤ -lam * (ε0 * Real.sqrt (2 * m * L) + m * ε0 ^ 2 / 2) := by
            have := mul_le_mul_of_nonneg_left hε hlam0; linarith
          have h2 : lam * ε0 = θ := by rw [hlam]; field_simp
          have h3 : θ * m = Real.sqrt (2 * m * L) := by rw [hθ]; field_simp
          have h4 : -lam * (ε0 * Real.sqrt (2 * m * L) + m * ε0 ^ 2 / 2) + m * (θ * (ε0 / 2) + θ ^ 2 / 2)
              = -(θ * Real.sqrt (2 * m * L)) + m * θ ^ 2 / 2 := by
            rw [← h2]; ring
          have h5 : -(θ * Real.sqrt (2 * m * L)) + m * θ ^ 2 / 2 = -L := by
            have h6 : m * θ ^ 2 / 2 = L := by
              have h8 : (θ * m) ^ 2 = 2 * m * L := by rw [h3, hsq]
              have h7 : (m:ℝ) * (m * θ ^ 2 - 2 * L) = 0 := by
                rw [show (m:ℝ) * (m * θ ^ 2 - 2 * L) = (θ * m) ^ 2 - 2 * m * L by ring, h8, sub_self]
              rcases mul_eq_zero.mp h7 with h9 | h9
              · exact absurd h9 hmR.ne'
              · linarith
            have : θ * Real.sqrt (2 * m * L) = 2 * L := by
              rw [← h3]; linear_combination 2 * h6
            linarith
          linarith
      _ = δ := by rw [hL, Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub, neg_neg,
            Real.exp_log hδ0]
noncomputable def comp_coef {C : Type} [DecidableEq C] (R : Finset C) (a : ℝ) (c : C)
    (y b : Bool) : ℝ :=
  if c ∈ R then (if b = y then a / (a - 1) else -1 / (a - 1)) else (if b = false then 1 else 0)
lemma comp_coef_sum {C : Type} [DecidableEq C] (R : Finset C) {a : ℝ} (c : C) (y : Bool)
    (ha : 1 < a) : ∑ b, comp_coef R a c y b = 1 := by
  have h1 : a - 1 ≠ 0 := by linarith
  unfold comp_coef
  by_cases hc : c ∈ R
  · cases y
    · simp only [hc, if_true, Fintype.sum_bool, Bool.true_eq_false, if_false]
      field_simp; ring
    · simp only [hc, if_true, Fintype.sum_bool, Bool.false_eq_true, if_false]
      field_simp; ring
  · simp [hc]
lemma comp_loc {C : Type} [DecidableEq C] (R : Finset C) {a : ℝ} (c : C) (β : Bool)
    (p : Bool → ℝ) (ha : 1 < a) (hirr : c ∉ R → p true = p false) :
    ∑ y : Bool, comp_r R a c β y * ∑ b : Bool, comp_coef R a c y b * p b = p β := by
  have h1 : a - 1 ≠ 0 := by linarith
  have h2 : 1 + a ≠ 0 := by linarith
  unfold comp_r comp_coef
  by_cases hc : c ∈ R
  · cases β
    · simp only [hc, if_true, Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, if_false]
      field_simp; ring
    · simp only [hc, if_true, Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, if_false]
      field_simp; ring
  · have := hirr hc
    cases β <;> simp [hc, this]
lemma comp_s_nonneg {C : Type} [DecidableEq C] (R : Finset C) {a : ℝ} (c : C) (y : Bool)
    (p : Bool → ℝ) (ha : 1 < a) (hp : ∀ b, 0 ≤ p b)
    (hdp : c ∈ R → p true ≤ a * p false ∧ p false ≤ a * p true) :
    0 ≤ ∑ b, comp_coef R a c y b * p b := by
  have h1 : 0 < a - 1 := by linarith
  unfold comp_coef
  by_cases hc : c ∈ R
  · obtain ⟨d1, d2⟩ := hdp hc
    cases y
    · simp only [hc, if_true, Fintype.sum_bool, Bool.true_eq_false, if_false]
      have : -1 / (a - 1) * p true + a / (a - 1) * p false = (a * p false - p true) / (a - 1) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) h1.le
    · simp only [hc, if_true, Fintype.sum_bool, Bool.false_eq_true, if_false]
      have : a / (a - 1) * p true + -1 / (a - 1) * p false = (a * p true - p false) / (a - 1) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) h1.le
  · simp only [hc, if_false, Fintype.sum_bool, Bool.true_eq_false, if_true]
    simp [hp false]
lemma comp_core {C 𝒯 : Type} [Fintype C] [DecidableEq C]
    (R : Finset C) (ε0 ε δ : ℝ) (hε0 : 0 < ε0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : ε0 * Real.sqrt (2 * R.card * Real.log (1 / δ)) + R.card * ε0 ^ 2 / 2 ≤ ε)
    (V : Set 𝒯) (P : C → Bool → 𝒯 → ℝ) (hP0 : ∀ c b T, 0 ≤ P c b T)
    (hirr : ∀ c ∉ R, ∀ T ∈ V, P c true T = P c false T)
    (hdp : ∀ c ∈ R, ∀ T ∈ V, P c true T ≤ exp ε0 * P c false T ∧
      P c false T ≤ exp ε0 * P c true T)
    (hsum : ∀ b : C → Bool, HasSum (fun T => V.indicator (fun T => ∏ c, P c (b c) T) T) 1)
    (A : Set 𝒯) :
    ∑' T, (A ∩ V).indicator (fun T => ∏ c, P c false T) T ≤
      exp ε * ∑' T, (A ∩ V).indicator (fun T => ∏ c, P c true T) T + δ := by
  have htail := comp_rr_tail R ε0 ε δ hε0 hδ0 hδ1 hε
  set a := exp ε0 with ha
  have ha1 : 1 < a := by rw [ha]; linarith [Real.add_one_le_exp ε0]
  set s : C → Bool → 𝒯 → ℝ := fun c y T => ∑ b, comp_coef R a c y b * P c b T with hs
  set K : (C → Bool) → 𝒯 → ℝ := fun y T => V.indicator (fun T => ∏ c, s c (y c) T) T with hK
  have hK2 : ∀ y T, K y T = ∑ b : C → Bool, (∏ c, comp_coef R a c (y c) (b c)) *
      V.indicator (fun T => ∏ c, P c (b c) T) T := by
    intro y T
    by_cases hT : T ∈ V
    · simp only [hK, hs, Set.indicator_of_mem hT]
      rw [Fintype.prod_sum (fun c b => comp_coef R a c (y c) b * P c b T)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.prod_mul_distrib]
    · simp [hK, hT]
  have hK3 : ∀ y, HasSum (K y) 1 := by
    intro y
    have h := hasSum_sum (s := (Finset.univ : Finset (C → Bool)))
      (fun b _ => (hsum b).mul_left (∏ c, comp_coef R a c (y c) (b c)))
    have e : (∑ b : C → Bool, (∏ c, comp_coef R a c (y c) (b c)) * 1) = 1 := by
      simp only [mul_one]
      rw [← Fintype.prod_sum (fun c b => comp_coef R a c (y c) b)]
      exact Finset.prod_eq_one fun c _ => comp_coef_sum R c (y c) ha1
    rw [e] at h
    have hf : K y = fun T => ∑ b : C → Bool, (∏ c, comp_coef R a c (y c) (b c)) *
        V.indicator (fun T => ∏ c, P c (b c) T) T := funext (hK2 y)
    rw [hf]; exact h
  have hK4 : ∀ y T, 0 ≤ K y T := by
    intro y T
    by_cases hT : T ∈ V
    · simp only [hK, Set.indicator_of_mem hT]
      exact Finset.prod_nonneg fun c _ => comp_s_nonneg R c (y c) (fun b => P c b T) ha1
        (fun b => hP0 c b T) (fun hc => hdp c hc T hT)
    · simp [hK, hT]
  have hK5 : ∀ β : Bool, ∀ T, V.indicator (fun T => ∏ c, P c β T) T =
      ∑ y : C → Bool, (∏ c, comp_r R a c β (y c)) * K y T := by
    intro β T
    by_cases hT : T ∈ V
    · simp only [hK, Set.indicator_of_mem hT]
      rw [Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm,
        ← Fintype.prod_sum (fun c y => comp_r R a c β y * s c y T)]
      refine Finset.prod_congr rfl fun c _ => ?_
      exact (comp_loc R c β (fun b => P c b T) ha1 (fun hc => hirr c hc T hT)).symm
    · simp [hK, hT]
  have hKs : ∀ y, Summable (K y) := fun y => (hK3 y).summable
  set KA : (C → Bool) → ℝ := fun y => ∑' T, A.indicator (K y) T with hKA
  have hKA0 : ∀ y, 0 ≤ KA y := fun y =>
    tsum_nonneg fun T => Set.indicator_nonneg (fun T _ => hK4 y T) T
  have hKA1 : ∀ y, KA y ≤ 1 := by
    intro y
    rw [← (hK3 y).tsum_eq]
    exact Summable.tsum_le_tsum (fun T => Set.indicator_le_self' (fun T _ => hK4 y T) T)
      ((hKs y).indicator A) (hKs y)
  have hL : ∀ β : Bool, ∑' T, (A ∩ V).indicator (fun T => ∏ c, P c β T) T =
      ∑ y : C → Bool, (∏ c, comp_r R a c β (y c)) * KA y := by
    intro β
    have e : ∀ T, (A ∩ V).indicator (fun T => ∏ c, P c β T) T =
        ∑ y : C → Bool, (∏ c, comp_r R a c β (y c)) * A.indicator (K y) T := by
      intro T
      rw [← Set.indicator_indicator]
      by_cases hA : T ∈ A
      · rw [Set.indicator_of_mem hA, hK5]
        simp [Set.indicator_of_mem hA]
      · rw [Set.indicator_of_notMem hA]
        simp [Set.indicator_of_notMem hA]
    rw [tsum_congr e, Summable.tsum_finsetSum (fun y _ => ((hKs y).indicator A).mul_left _)]
    exact Finset.sum_congr rfl fun y _ => tsum_mul_left
  rw [hL false, hL true, Finset.mul_sum]
  have key : ∑ y : C → Bool, (∏ c, comp_r R a c false (y c)) * KA y -
      ∑ y : C → Bool, exp ε * ((∏ c, comp_r R a c true (y c)) * KA y) ≤
      ∑ y : C → Bool, max ((∏ c, comp_r R a c false (y c)) -
        exp ε * ∏ c, comp_r R a c true (y c)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro y _
    have h1 := hKA0 y
    have h2 := hKA1 y
    have hm := le_max_left ((∏ c, comp_r R a c false (y c)) -
        exp ε * ∏ c, comp_r R a c true (y c)) 0
    have hm0 := le_max_right ((∏ c, comp_r R a c false (y c)) -
        exp ε * ∏ c, comp_r R a c true (y c)) 0
    nlinarith [mul_le_mul_of_nonneg_right hm h1, mul_le_mul_of_nonneg_left h2 hm0]
  linarith
end CompHelpers
theorem compose {C 𝒯 : Type} [Fintype C] [Countable 𝒯]
    (R : Finset C) (ε0 ε δ : ℝ) (hε0 : 0 ≤ ε0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : ε0 * Real.sqrt (2 * R.card * Real.log (1 / δ)) + R.card * ε0 ^ 2 / 2 ≤ ε)
    (V : Set 𝒯) (π : C → Bool → 𝒯 → ENNReal) (hle : ∀ c b T, π c b T ≤ 1)
    (hirr : ∀ c ∉ R, ∀ T ∈ V, π c true T = π c false T)
    (hdp : ∀ c ∈ R, ∀ T ∈ V, π c true T ≤ ENNReal.ofReal (Real.exp ε0) * π c false T ∧
      π c false T ≤ ENNReal.ofReal (Real.exp ε0) * π c true T)
    (hsum : ∀ b : C → Bool, ∑' T, V.indicator (fun T => ∏ c, π c (b c) T) T = 1)
    (A : Set 𝒯) :
    ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c false T) T ≤
      ENNReal.ofReal (Real.exp ε) * ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c true T) T +
        ENNReal.ofReal δ := by
  classical
  set P : C → Bool → 𝒯 → ℝ := fun c b T => (π c b T).toReal with hP
  have hne : ∀ c b T, π c b T ≠ ⊤ := fun c b T =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle c b T)
  have hπ : ∀ c b T, π c b T = ENNReal.ofReal (P c b T) := fun c b T =>
    (ENNReal.ofReal_toReal (hne c b T)).symm
  have hP0 : ∀ c b T, 0 ≤ P c b T := fun _ _ _ => ENNReal.toReal_nonneg
  have hindb : ∀ (s : Set 𝒯) (b : C → Bool) (T : 𝒯),
      s.indicator (fun T => ∏ c, π c (b c) T) T =
        ENNReal.ofReal (s.indicator (fun T => ∏ c, P c (b c) T) T) := by
    intro s b T
    by_cases hT : T ∈ s
    · rw [Set.indicator_of_mem hT, Set.indicator_of_mem hT,
        ENNReal.ofReal_prod_of_nonneg (fun c _ => hP0 c (b c) T)]
      exact Finset.prod_congr rfl fun c _ => hπ c (b c) T
    · simp [hT]
  have hindc : ∀ (s : Set 𝒯) (β : Bool) (T : 𝒯),
      s.indicator (fun T => ∏ c, π c β T) T =
        ENNReal.ofReal (s.indicator (fun T => ∏ c, P c β T) T) := fun s β T => hindb s (fun _ => β) T
  have hnn : ∀ (s : Set 𝒯) (b : C → Bool) (T : 𝒯),
      0 ≤ s.indicator (fun T => ∏ c, P c (b c) T) T := fun s b T =>
    Set.indicator_nonneg (fun T _ => Finset.prod_nonneg fun c _ => hP0 c (b c) T) T
  have hsumR : ∀ b : C → Bool, HasSum (fun T => V.indicator (fun T => ∏ c, P c (b c) T) T) 1 := by
    intro b
    have h1 := hsum b
    rw [tsum_congr (hindb V b)] at h1
    have hsm : Summable (fun T => V.indicator (fun T => ∏ c, P c (b c) T) T) := by
      have := ENNReal.summable_toReal
        (f := fun T => ENNReal.ofReal (V.indicator (fun T => ∏ c, P c (b c) T) T))
        (by rw [h1]; exact ENNReal.one_ne_top)
      exact this.congr fun T => ENNReal.toReal_ofReal (hnn V b T)
    have h2 := ENNReal.ofReal_tsum_of_nonneg (hnn V b) hsm
    rw [← h2] at h1
    have h3 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (tsum_nonneg (hnn V b)), ENNReal.toReal_one] at h3
    rw [← h3]; exact hsm.hasSum
  have hsmAV : ∀ β : Bool,
      Summable (fun T => (A ∩ V).indicator (fun T => ∏ c, P c β T) T) := by
    intro β
    refine Summable.of_nonneg_of_le (fun T => hnn (A ∩ V) (fun _ => β) T) (fun T => ?_)
      (hsumR (fun _ => β)).summable
    rw [← Set.indicator_indicator]
    exact Set.indicator_le_self' (fun T _ => hnn V (fun _ => β) T) T
  have hconv : ∀ β : Bool, ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c β T) T =
      ENNReal.ofReal (∑' T, (A ∩ V).indicator (fun T => ∏ c, P c β T) T) := by
    intro β
    rw [ENNReal.ofReal_tsum_of_nonneg (fun T => hnn (A ∩ V) (fun _ => β) T) (hsmAV β)]
    exact tsum_congr fun T => hindc (A ∩ V) β T
  rw [hconv false, hconv true, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun T =>
      hnn (A ∩ V) (fun _ => true) T)) hδ0.le]
  apply ENNReal.ofReal_le_ofReal
  rcases hε0.eq_or_lt with h0 | h0
  · have heq : ∀ T, (A ∩ V).indicator (fun T => ∏ c, P c false T) T =
        (A ∩ V).indicator (fun T => ∏ c, P c true T) T := by
      intro T
      by_cases hT : T ∈ A ∩ V
      · rw [Set.indicator_of_mem hT, Set.indicator_of_mem hT]
        refine Finset.prod_congr rfl fun c _ => ?_
        by_cases hc : c ∈ R
        · obtain ⟨d1, d2⟩ := hdp c hc T hT.2
          rw [← h0, Real.exp_zero, ENNReal.ofReal_one, one_mul] at d1 d2
          exact congrArg ENNReal.toReal (le_antisymm d2 d1)
        · exact congrArg ENNReal.toReal (hirr c hc T hT.2).symm
      · simp [hT]
    rw [tsum_congr heq]
    have hεnn : 0 ≤ ε := by
      have : 0 ≤ ε0 * Real.sqrt (2 * R.card * Real.log (1 / δ)) + R.card * ε0 ^ 2 / 2 :=
        add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _))
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_two)
      linarith
    have hL0 : 0 ≤ ∑' T, (A ∩ V).indicator (fun T => ∏ c, P c true T) T :=
      tsum_nonneg fun T => hnn (A ∩ V) (fun _ => true) T
    nlinarith [Real.add_one_le_exp ε]
  · refine comp_core R ε0 ε δ h0 hδ0 hδ1 hε V P hP0 ?_ ?_ hsumR A
    · intro c hc T hT
      show (π c true T).toReal = (π c false T).toReal
      rw [hirr c hc T hT]
    · intro c hc T hT
      obtain ⟨d1, d2⟩ := hdp c hc T hT
      constructor
      · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hne c false T)) d1
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
      · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hne c true T)) d2
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
end HADA


open HADA
theorem solution {C 𝒯 : Type} [Fintype C] [Countable 𝒯]
    (R : Finset C) (ε0 ε δ : ℝ) (hε0 : 0 ≤ ε0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : ε0 * Real.sqrt (2 * R.card * Real.log (1 / δ)) + R.card * ε0 ^ 2 / 2 ≤ ε)
    (V : Set 𝒯) (π : C → Bool → 𝒯 → ENNReal) (hle : ∀ c b T, π c b T ≤ 1)
    (hirr : ∀ c ∉ R, ∀ T ∈ V, π c true T = π c false T)
    (hdp : ∀ c ∈ R, ∀ T ∈ V, π c true T ≤ ENNReal.ofReal (Real.exp ε0) * π c false T ∧
      π c false T ≤ ENNReal.ofReal (Real.exp ε0) * π c true T)
    (hsum : ∀ b : C → Bool, ∑' T, V.indicator (fun T => ∏ c, π c (b c) T) T = 1)
    (A : Set 𝒯) :
    ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c false T) T ≤
      ENNReal.ofReal (Real.exp ε) * ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c true T) T +
        ENNReal.ofReal δ := @HADA.compose C 𝒯 _ _ R ε0 ε δ hε0 hδ0 hδ1 hε V π hle hirr hdp hsum A
