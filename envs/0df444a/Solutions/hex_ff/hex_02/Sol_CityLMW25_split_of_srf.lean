-- Prove2me | solution 1 for CityLMW25.split_of_srf
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T19:52:14.270144+00:00
-- url     : https://prove2.me/submissions/64063d1a-893d-451d-996b-86a75fa462e0

import Mathlib
import Definitions.hex_cd.hex_fe.Def_CityLMW25


namespace CityLMW25

open Real

lemma log_three_gt : (1.09 : ℝ) < log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have h2 : exp (0.09 : ℝ) ≤ 1 / 0.91 := by
    have := Real.add_one_le_exp (-0.09 : ℝ)
    rw [Real.exp_neg] at this
    rw [le_div_iff₀ (by norm_num)]
    have hp := Real.exp_pos (0.09 : ℝ)
    have : (0.91 : ℝ) ≤ (exp 0.09)⁻¹ := by linarith
    calc exp 0.09 * 0.91 ≤ exp 0.09 * (exp 0.09)⁻¹ := by gcongr
      _ = 1 := by field_simp
  have e : exp (1.09 : ℝ) = exp 1 * exp 0.09 := by rw [← Real.exp_add]; norm_num
  rw [e]
  calc exp 1 * exp 0.09 ≤ 2.7182818286 * (1 / 0.91) := by
        gcongr
    _ < 3 := by norm_num

lemma log_three_lt : log 3 < (1.1 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.1 by norm_num)
  have e : exp (1.1 : ℝ) = exp 1 * exp 0.1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  calc (3 : ℝ) < 2.7182818283 * (1 + 0.1 + 0.1 ^ 2 / 2) := by norm_num
    _ ≤ exp 1 * exp 0.1 := by gcongr

/-- Gibbs' inequality for the binary entropy against a sub-probability `(a, b)`. -/
lemma binEntropy_le_gibbs {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ 1) : binEntropy p ≤ -p * log a - (1 - p) * log b := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have key : ∀ x c : ℝ, 0 ≤ x → 0 < c → negMulLog x ≤ -x * log c + (c - x) := by
    intro x c hx hc
    rcases hx.lt_or_eq with hx | rfl
    · rw [negMulLog]
      have := Real.log_le_sub_one_of_pos (show 0 < c / x by positivity)
      rw [Real.log_div hc.ne' hx.ne'] at this
      have h2 : x * (log c - log x) ≤ x * (c / x - 1) := mul_le_mul_of_nonneg_left this hx.le
      have h3 : x * (c / x) = c := by field_simp
      rw [mul_sub, mul_sub, h3, mul_one] at h2
      linarith
    · simp; linarith
  have h1 := key p a hp0 ha
  have h2 := key (1 - p) b (by linarith) hb
  linarith

lemma hb_le_of_le_two_fifths {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 2 / 5) : hb p ≤ 99 / 100 := by
  have hl2 := Real.log_two_gt_d9
  have g := binEntropy_le_gibbs hp0 (by linarith) (show (0:ℝ) < 1/3 by norm_num)
    (show (0:ℝ) < 2/3 by norm_num) (by norm_num)
  have e1 : log (1 / 3 : ℝ) = - log 3 := by rw [one_div, Real.log_inv]
  have e2 : log (2 / 3 : ℝ) = log 2 - log 3 := Real.log_div (by norm_num) (by norm_num)
  rw [e1, e2] at g
  have h3 := log_three_lt
  unfold hb
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma hb_three_tenths : hb (1 / 10 + 1 / 5) ≤ 9 / 10 := by
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have g := binEntropy_le_gibbs (p := 1 / 10 + 1 / 5) (by norm_num) (by norm_num)
    (show (0:ℝ) < 1/4 by norm_num) (show (0:ℝ) < 3/4 by norm_num) (by norm_num)
  have e1 : log (1 / 4 : ℝ) = - (2 * log 2) := by
    rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e2 : log (3 / 4 : ℝ) = log 3 - 2 * log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [e1, e2] at g
  have h3 := log_three_gt
  unfold hb
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Statistical distance basics -/

lemma pmass_nonneg {Ω α : Type*} [Fintype Ω] (X : Ω → α) (a : α) : 0 ≤ pmass X a := by
  unfold pmass prob; positivity

lemma sum_pmass_le_one {Ω α : Type*} [Fintype Ω] [Fintype α] (X : Ω → α) :
    ∑ a, pmass X a ≤ 1 := by
  classical
  unfold pmass prob
  rw [← Finset.sum_div]
  have : (∑ a, ((Finset.univ.filter fun ω => X ω = a).card : ℝ)) = Fintype.card Ω := by
    rw [← Nat.cast_sum]
    congr 1
    symm
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := X) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [this]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · rw [h]; simp
  · rw [div_self (by exact_mod_cast h.ne')]

lemma sd_nonneg {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    (X : Ω₁ → α) (Y : Ω₂ → α) : 0 ≤ sd X Y := by
  unfold sd; positivity

lemma sd_le_one {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    (X : Ω₁ → α) (Y : Ω₂ → α) : sd X Y ≤ 1 := by
  unfold sd
  have h : ∑ a, |pmass X a - pmass Y a| ≤ ∑ a, (pmass X a + pmass Y a) := by
    apply Finset.sum_le_sum; intro a _
    rw [abs_le]; constructor <;> linarith [pmass_nonneg X a, pmass_nonneg Y a]
  rw [Finset.sum_add_distrib] at h
  linarith [sum_pmass_le_one X, sum_pmass_le_one Y]

end CityLMW25

/-! Finite Shannon entropy toolkit for random variables on uniform finite coins. -/

namespace CityLMW25

open Real Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- Entropy in nats. -/
noncomputable def Hn {α : Type*} [Fintype α] (X : Ω → α) : ℝ := ∑ a, negMulLog (pmass X a)

lemma entropy_eq {α : Type*} [Fintype α] (X : Ω → α) : entropy X = Hn X / log 2 := rfl

lemma pmass_eq {α : Type*} (X : Ω → α) (a : α) :
    pmass X a = (#(univ.filter fun ω => X ω = a) : ℝ) / Fintype.card Ω := by
  unfold pmass prob; rfl

lemma pmass_le_one {α : Type*} (X : Ω → α) (a : α) : pmass X a ≤ 1 := by
  rw [pmass_eq]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by rw [card_univ])

lemma sum_pmass {α : Type*} [Fintype α] [Nonempty Ω] (X : Ω → α) : ∑ a, pmass X a = 1 := by
  simp only [pmass_eq]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have : ∑ a, #(univ.filter fun ω => X ω = a) = Fintype.card Ω := by
    symm; rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := X) (t := Finset.univ) (fun _ _ => mem_univ _)
  rw [this, div_self (by exact_mod_cast Fintype.card_ne_zero)]

/-- Marginalisation. -/
lemma sum_pmass_pair {α β : Type*} [Fintype β] (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b, pmass (fun ω => (X ω, Y ω)) (a, b) = pmass X a := by
  simp only [pmass_eq]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  rw [Finset.card_eq_sum_card_fiberwise (f := Y) (t := Finset.univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]
  congr 1; ext ω; simp [Prod.ext_iff]

lemma sum_pmass_pair' {α β : Type*} [Fintype α] (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a, pmass (fun ω => (X ω, Y ω)) (a, b) = pmass Y b := by
  have := sum_pmass_pair Y X b
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [pmass_eq]
  congr 3; ext ω; simp [Prod.ext_iff, and_comm]

lemma negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (x + y) ≤ negMulLog x + negMulLog y := by
  rcases hx.lt_or_eq with hx | rfl
  · rcases hy.lt_or_eq with hy | rfl
    · simp only [negMulLog]
      have h1 : log x ≤ log (x + y) := log_le_log hx (by linarith)
      have h2 : log y ≤ log (x + y) := log_le_log hy (by linarith)
      nlinarith
    · simp
  · simp

lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, negMulLog (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine (negMulLog_add_le (hf i (mem_insert_self _ _))
      (sum_nonneg fun j hj => hf j (mem_insert_of_mem hj))).trans ?_
    gcongr
    exact ih fun j hj => hf j (mem_insert_of_mem hj)

/-- `H(X) ≤ H(X, Y)`. -/
lemma Hn_le_pair {α β : Type*} [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β) :
    Hn X ≤ Hn fun ω => (X ω, Y ω) := by
  unfold Hn
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_pmass_pair X Y a]
  exact negMulLog_sum_le _ _ fun b _ => pmass_nonneg _ _

/-- Per-term Gibbs bound. -/
lemma negMulLog_le_gibbs {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : 0 < x → 0 < c) :
    negMulLog x ≤ -x * log c + (c - x) := by
  rcases hx.lt_or_eq with hx | rfl
  · have hc := hxc hx
    rw [negMulLog]
    have := Real.log_le_sub_one_of_pos (show 0 < c / x by positivity)
    rw [Real.log_div hc.ne' hx.ne'] at this
    have h2 : x * (log c - log x) ≤ x * (c / x - 1) := mul_le_mul_of_nonneg_left this hx.le
    have h3 : x * (c / x) = c := by field_simp
    rw [mul_sub, mul_sub, h3, mul_one] at h2
    linarith
  · simp; linarith

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

lemma sum_prob_and {β : Type*} [Fintype β] (P : Ω → Prop) (Y : Ω → β) :
    ∑ b, prob (fun ω => P ω ∧ Y ω = b) = prob P := by
  unfold prob
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  rw [Finset.card_eq_sum_card_fiberwise (f := Y) (t := Finset.univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]
  congr

lemma prob_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : prob P = prob Q := by
  have : P = Q := funext fun ω => propext (h ω)
  rw [this]

lemma prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by unfold prob; positivity

/-- Abstract submodularity of `∑ negMulLog` for a joint distribution and its marginals. -/
lemma submod_abstract {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α → β → γ → ℝ) (Pac : α → γ → ℝ) (Pbc : β → γ → ℝ) (Pc : γ → ℝ)
    (hP : ∀ a b c, 0 ≤ P a b c)
    (m1 : ∀ a c, ∑ b, P a b c = Pac a c) (m2 : ∀ b c, ∑ a, P a b c = Pbc b c)
    (m3 : ∀ c, ∑ a, Pac a c = Pc c) (m4 : ∀ c, ∑ b, Pbc b c = Pc c) :
    (∑ a, ∑ b, ∑ c, negMulLog (P a b c)) + ∑ c, negMulLog (Pc c) ≤
      (∑ a, ∑ c, negMulLog (Pac a c)) + ∑ b, ∑ c, negMulLog (Pbc b c) := by
  have hac : ∀ a c, 0 ≤ Pac a c := fun a c => m1 a c ▸ sum_nonneg fun b _ => hP a b c
  have hbc : ∀ b c, 0 ≤ Pbc b c := fun b c => m2 b c ▸ sum_nonneg fun a _ => hP a b c
  have hc : ∀ c, 0 ≤ Pc c := fun c => m3 c ▸ sum_nonneg fun a _ => hac a c
  set q : α → β → γ → ℝ := fun a b c => Pac a c * Pbc b c / Pc c with hq
  have hqnn : ∀ a b c, 0 ≤ q a b c := fun a b c => by
    simp only [hq]; exact div_nonneg (mul_nonneg (hac a c) (hbc b c)) (hc c)
  have hle_ac : ∀ a b c, P a b c ≤ Pac a c := fun a b c => by
    rw [← m1]; exact single_le_sum (fun b _ => hP a b c) (mem_univ b)
  have hle_bc : ∀ a b c, P a b c ≤ Pbc b c := fun a b c => by
    rw [← m2]; exact single_le_sum (fun a _ => hP a b c) (mem_univ a)
  have hle_c : ∀ a c, Pac a c ≤ Pc c := fun a c => by
    rw [← m3]; exact single_le_sum (fun a _ => hac a c) (mem_univ a)
  -- per-term Gibbs
  have term : ∀ a b c, negMulLog (P a b c) ≤
      -(P a b c) * (log (Pac a c) + log (Pbc b c) - log (Pc c)) + (q a b c - P a b c) := by
    intro a b c
    rcases (hP a b c).lt_or_eq with hp | hp
    · have h1 : 0 < Pac a c := lt_of_lt_of_le hp (hle_ac a b c)
      have h2 : 0 < Pbc b c := lt_of_lt_of_le hp (hle_bc a b c)
      have h3 : 0 < Pc c := lt_of_lt_of_le h1 (hle_c a c)
      have g := negMulLog_le_gibbs (hP a b c) (hqnn a b c) (fun _ => by simp only [hq]; positivity)
      have : log (q a b c) = log (Pac a c) + log (Pbc b c) - log (Pc c) := by
        simp only [hq]; rw [log_div (by positivity) h3.ne', log_mul h1.ne' h2.ne']
      rw [this] at g; exact g
    · rw [← hp]; simpa using hqnn a b c
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) =>
    sum_le_sum fun c (_ : c ∈ univ) => term a b c
  -- evaluate the right-hand side
  have e1 : ∑ a, ∑ b, ∑ c, -(P a b c) * (log (Pac a c) + log (Pbc b c) - log (Pc c)) =
      (∑ a, ∑ c, negMulLog (Pac a c)) + (∑ b, ∑ c, negMulLog (Pbc b c)) -
        ∑ c, negMulLog (Pc c) := by
    have ea : ∑ a, ∑ b, ∑ c, P a b c * log (Pac a c) = ∑ a, ∑ c, Pac a c * log (Pac a c) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
      rw [← sum_mul, m1]
    have eb : ∑ a, ∑ b, ∑ c, P a b c * log (Pbc b c) = ∑ b, ∑ c, Pbc b c * log (Pbc b c) := by
      rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
      rw [← sum_mul, m2]
    have ec : ∑ a, ∑ b, ∑ c, P a b c * log (Pc c) = ∑ c, Pc c * log (Pc c) := by
      have : ∑ a, ∑ b, ∑ c, P a b c * log (Pc c) = ∑ a, ∑ c, Pac a c * log (Pc c) := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
        rw [← sum_mul, m1]
      rw [this, sum_comm]; refine sum_congr rfl fun c _ => ?_
      rw [← sum_mul, m3]
    simp only [negMulLog, neg_mul, sum_neg_distrib, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib]
    rw [ea, eb, ec]
  have e2 : ∑ a, ∑ b, ∑ c, (q a b c - P a b c) ≤ 0 := by
    simp only [sum_sub_distrib]
    have hPc : ∑ a, ∑ b, ∑ c, P a b c = ∑ c, Pc c := by
      have : ∑ a, ∑ b, ∑ c, P a b c = ∑ a, ∑ c, Pac a c := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun c _ => m1 a c
      rw [this, sum_comm]; exact sum_congr rfl fun c _ => m3 c
    have hq' : ∑ a, ∑ b, ∑ c, q a b c ≤ ∑ c, Pc c := by
      have : ∑ a, ∑ b, ∑ c, q a b c = ∑ c, (∑ a, Pac a c) * (∑ b, Pbc b c) / Pc c := by
        have h1 : ∑ a, ∑ b, ∑ c, q a b c = ∑ a, ∑ c, ∑ b, q a b c :=
          sum_congr rfl fun a _ => sum_comm
        rw [h1, sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_div]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_div]
      rw [this]
      refine sum_le_sum fun c _ => ?_
      rw [m3, m4]
      rcases (hc c).lt_or_eq with h | h
      · rw [mul_div_assoc, div_self h.ne', mul_one]
      · rw [← h]; simp
    linarith
  simp only [sum_add_distrib] at hsum
  linarith [e1, e2, hsum]

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

lemma pmass_triple {α β γ : Type*} (A : Ω → α) (B : Ω → β) (C : Ω → γ) (a : α) (b : β) (c : γ) :
    pmass (fun ω => (A ω, B ω, C ω)) (a, b, c) = prob fun ω => A ω = a ∧ B ω = b ∧ C ω = c := by
  unfold pmass; exact prob_congr fun ω => by simp [Prod.ext_iff]

lemma pmass_pair {α β : Type*} (A : Ω → α) (B : Ω → β) (a : α) (b : β) :
    pmass (fun ω => (A ω, B ω)) (a, b) = prob fun ω => A ω = a ∧ B ω = b := by
  unfold pmass; exact prob_congr fun ω => by simp [Prod.ext_iff]

/-- Submodularity: `H(A,B,C) + H(C) ≤ H(A,C) + H(B,C)`. -/
lemma Hn_submod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    Hn (fun ω => (A ω, B ω, C ω)) + Hn C ≤
      Hn (fun ω => (A ω, C ω)) + Hn (fun ω => (B ω, C ω)) := by
  have h := submod_abstract (fun a b c => pmass (fun ω => (A ω, B ω, C ω)) (a, b, c))
    (fun a c => pmass (fun ω => (A ω, C ω)) (a, c)) (fun b c => pmass (fun ω => (B ω, C ω)) (b, c))
    (pmass C) (fun a b c => pmass_nonneg _ _)
    (fun a c => by
      simp only [pmass_triple, pmass_pair]
      rw [← sum_prob_and (fun ω => A ω = a ∧ C ω = c) B]
      exact sum_congr rfl fun b _ => prob_congr fun ω => by simp only [Prod.mk.injEq]; tauto)
    (fun b c => by
      simp only [pmass_triple, pmass_pair]
      rw [← sum_prob_and (fun ω => B ω = b ∧ C ω = c) A]
      exact sum_congr rfl fun a _ => prob_congr fun ω => by simp only [Prod.mk.injEq]; tauto)
    (fun c => sum_pmass_pair' A C c) (fun c => sum_pmass_pair' B C c)
  unfold Hn
  simp only [Fintype.sum_prod_type]
  exact h

/-- Entropy is invariant under injective relabelling. -/
lemma Hn_comp_injective {α β : Type*} [Fintype α] [Fintype β] (X : Ω → α) (g : α → β)
    (hg : Function.Injective g) : Hn (g ∘ X) = Hn X := by
  unfold Hn
  symm
  refine Fintype.sum_of_injective g hg _ _ (fun b hb => ?_) (fun a => ?_)
  · have : pmass (g ∘ X) b = 0 := by
      unfold pmass prob
      have : (univ.filter fun ω => (g ∘ X) ω = b) = ∅ := by
        ext ω; simp only [mem_filter, mem_univ, true_and, Function.comp, Finset.notMem_empty,
          iff_false]
        intro h; exact hb ⟨X ω, h⟩
      rw [this]; simp
    rw [this, negMulLog_zero]
  · congr 1; unfold pmass; exact prob_congr fun ω => by simp [hg.eq_iff]

lemma Hn_le_pair' {α β : Type*} [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β) :
    Hn Y ≤ Hn fun ω => (X ω, Y ω) := by
  have := Hn_le_pair Y X
  rw [show (fun ω => (X ω, Y ω)) = Prod.swap ∘ (fun ω => (Y ω, X ω)) from rfl,
    Hn_comp_injective _ _ Prod.swap_injective]
  exact this

/-- Data processing: `H(f X) ≤ H(X)`. -/
lemma Hn_comp_le {α β : Type*} [Fintype α] [Fintype β] (X : Ω → α) (f : α → β) :
    Hn (f ∘ X) ≤ Hn X := by
  have h1 := Hn_le_pair (f ∘ X) X
  have h2 : (fun ω => ((f ∘ X) ω, X ω)) = (fun a => (f a, a)) ∘ X := rfl
  rw [h2, Hn_comp_injective _ _ (fun a b h => (Prod.ext_iff.1 h).2)] at h1
  exact h1

lemma Hn_congr_of_functions {α β : Type*} [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β)
    (f : α → β) (g : β → α) (hf : ∀ ω, Y ω = f (X ω)) (hg : ∀ ω, X ω = g (Y ω)) :
    Hn X = Hn Y := by
  have e1 : Y = f ∘ X := funext hf
  have e2 : X = g ∘ Y := funext hg
  apply le_antisymm
  · conv_lhs => rw [e2]
    exact Hn_comp_le Y g
  · conv_lhs => rw [e1]
    exact Hn_comp_le X f

lemma Hn_const {α : Type*} [Fintype α] (a : α) : Hn (fun _ : Ω => a) = 0 := by
  unfold Hn
  refine sum_eq_zero fun b _ => ?_
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · unfold pmass prob; simp
  · by_cases h : b = a
    · subst h
      have : pmass (fun _ : Ω => b) b = 1 := by
        unfold pmass prob; simp [Fintype.card_ne_zero]
      rw [this, negMulLog_one]
    · have : pmass (fun _ : Ω => a) b = 0 := by
        unfold pmass prob; simp [Ne.symm h]
      rw [this, negMulLog_zero]

/-- Subadditivity: `H(X, Y) ≤ H(X) + H(Y)`. -/
lemma Hn_pair_le {α β : Type*} [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β) :
    Hn (fun ω => (X ω, Y ω)) ≤ Hn X + Hn Y := by
  have h := Hn_submod X Y (fun _ => ())
  rw [Hn_const] at h
  have e1 : Hn (fun ω => (X ω, Y ω, ())) = Hn (fun ω => (X ω, Y ω)) :=
    Hn_congr_of_functions _ _ (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2, ())) (fun _ => rfl)
      (fun _ => rfl)
  have e2 : Hn (fun ω => (X ω, ())) = Hn X :=
    Hn_congr_of_functions _ _ Prod.fst (fun a => (a, ())) (fun _ => rfl) (fun _ => rfl)
  have e3 : Hn (fun ω => (Y ω, ())) = Hn Y :=
    Hn_congr_of_functions _ _ Prod.fst (fun a => (a, ())) (fun _ => rfl) (fun _ => rfl)
  linarith

lemma Hn_nonneg {α : Type*} [Fintype α] (X : Ω → α) : 0 ≤ Hn X :=
  sum_nonneg fun a _ => negMulLog_nonneg (pmass_nonneg _ _) (pmass_le_one _ _)

/-- `H(X) ≤ log |α|`. -/
lemma Hn_le_log_card {α : Type*} [Fintype α] (X : Ω → α) : Hn X ≤ log (Fintype.card α) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have : Hn X = 0 := by
      unfold Hn; refine sum_eq_zero fun a _ => ?_; unfold pmass prob; simp
    rw [this]
    rcases isEmpty_or_nonempty α with hα | hα
    · simp
    · exact log_nonneg (by exact_mod_cast Fintype.card_pos)
  · have hα : Nonempty α := ⟨X (Classical.arbitrary Ω)⟩
    have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    have : ∀ a, negMulLog (pmass X a) ≤ -(pmass X a) * log (1 / Fintype.card α) +
        (1 / Fintype.card α - pmass X a) :=
      fun a => negMulLog_le_gibbs (pmass_nonneg _ _) (by positivity) (fun _ => by positivity)
    have hs := sum_le_sum fun a (_ : a ∈ univ) => this a
    unfold Hn
    refine hs.trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_sub_distrib, sum_pmass, sum_const, card_univ, nsmul_eq_mul]
    simp only [neg_mul, sum_neg_distrib, ← sum_mul, sum_pmass, one_div, log_inv]
    field_simp
    ring

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- Subadditivity over the coordinates of a bit string. -/
lemma Hn_le_sum_coords : ∀ {N : ℕ} (X : Ω → Fin N → Bool),
    Hn X ≤ ∑ j, Hn fun ω => X ω j
  | 0, X => by
    have : X = fun _ => (Fin.elim0 : Fin 0 → Bool) := funext fun ω => funext fun j => j.elim0
    rw [this, Hn_const]; simp
  | N + 1, X => by
    have e : Hn X = Hn fun ω => (X ω 0, Fin.tail (X ω)) :=
      Hn_congr_of_functions _ _ (fun p => (p 0, Fin.tail p)) (fun q => Fin.cons q.1 q.2)
        (fun _ => rfl) (fun ω => by simp)
    rw [e, Fin.sum_univ_succ]
    refine (Hn_pair_le _ _).trans ?_
    gcongr
    exact Hn_le_sum_coords (fun ω => Fin.tail (X ω))

/-- Entropy of a bit. -/
lemma Hn_bool [Nonempty Ω] (Y : Ω → Bool) : Hn Y = binEntropy (pmass Y true) := by
  unfold Hn
  have hs := sum_pmass Y
  rw [Fintype.sum_bool] at hs
  rw [Fintype.sum_bool, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show pmass Y false = 1 - pmass Y true by linarith]

lemma binEntropy_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    binEntropy p ≤ binEntropy q :=
  binEntropy_strictMonoOn.monotoneOn ⟨hp, by linarith⟩ ⟨by linarith, by linarith⟩ hpq

lemma hb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ hb p := by
  unfold hb; exact div_nonneg (binEntropy_nonneg hp0 hp1) (log_nonneg (by norm_num))

theorem entropy_weight' {Ω : Type} [Fintype Ω] {N : ℕ} (X : Ω → Fin N → Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hw : ∑ ω, (weight (X ω) : ℝ) ≤ ε * N * Fintype.card Ω) :
    entropy X ≤ hb ε * N := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have : Hn X = 0 := by
      unfold Hn; refine sum_eq_zero fun a _ => ?_; unfold pmass prob; simp
    rw [entropy_eq, this, zero_div]
    exact mul_nonneg (hb_nonneg hε0 (by linarith)) (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : Hn X = 0 := by
      have : X = fun _ => (Fin.elim0 : Fin 0 → Bool) := funext fun ω => funext fun j => j.elim0
      rw [this, Hn_const]
    rw [entropy_eq, this]; simp
  set p : Fin N → ℝ := fun j => pmass (fun ω => X ω j) true with hp
  have hp01 : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨pmass_nonneg _ _, pmass_le_one _ _⟩
  have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- sum of the marginals
  have hsum : ∑ j, p j = (∑ ω, (weight (X ω) : ℝ)) / Fintype.card Ω := by
    simp only [hp, pmass_eq, ← sum_div, weight]
    congr 1
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]; congr 1; funext y; congr 1; funext x; split_ifs <;> rfl
  have hmean : (∑ j, p j) / N ≤ ε := by
    rw [hsum, div_div, div_le_iff₀ (by positivity)]
    linarith
  -- Jensen
  have hJ := (strictConcave_binEntropy.concaveOn).le_map_sum (t := univ)
    (w := fun _ => (1 / N : ℝ)) (p := p) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun j _ => hp01 j)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hm0 : 0 ≤ 1 / (N : ℝ) * ∑ j, p j := by
    have := sum_nonneg fun j (_ : j ∈ univ) => (hp01 j).1; positivity
  have hmono := binEntropy_mono hm0 (by rw [one_div_mul_eq_div]; exact hmean) hε
  have hsub := Hn_le_sum_coords X
  have hbits : ∀ j, Hn (fun ω => X ω j) = binEntropy (p j) := fun j => Hn_bool _
  simp only [hbits] at hsub
  rw [entropy_eq]
  unfold hb
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (log_pos (by norm_num))]
  have : ∑ j, binEntropy (p j) ≤ N * binEntropy ε := by
    have h2 : 1 / (N : ℝ) * ∑ j, binEntropy (p j) ≤ binEntropy ε := hJ.trans hmono
    rw [one_div, inv_mul_le_iff₀ hNpos] at h2
    exact h2
  linarith

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

/-- Sum of `G ∘ V` over the coins, via the distribution of `V`. -/
lemma sum_comp_eq_pmass {Ω α : Type*} [Fintype Ω] [Fintype α] (V : Ω → α) (G : α → ℝ) :
    ∑ ω, G (V ω) = Fintype.card Ω * ∑ v, pmass V v * G v := by
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · have : IsEmpty Ω := Fintype.card_eq_zero_iff.1 h
    simp [h]
  · rw [mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := V) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    rw [pmass_eq, ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast h.ne')]
    rw [sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2], sum_const, nsmul_eq_mul]

/-- A `[0,1]`-valued test distinguishes two distributions by at most their statistical
distance. -/
lemma sum_pmass_mul_le_sd {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    [Nonempty Ω₁] [Nonempty Ω₂] (V₁ : Ω₁ → α) (V₂ : Ω₂ → α) (G : α → ℝ)
    (hG0 : ∀ v, 0 ≤ G v) (hG1 : ∀ v, G v ≤ 1) :
    ∑ v, pmass V₁ v * G v ≤ ∑ v, pmass V₂ v * G v + sd V₁ V₂ := by
  have h1 := sum_pmass V₁
  have h2 := sum_pmass V₂
  -- ∑ (p₁ - p₂) G ≤ ∑ (p₁ - p₂)⁺ = ½ ∑ |p₁ - p₂|
  have key : ∀ v, (pmass V₁ v - pmass V₂ v) * G v ≤
      (1 / 2) * |pmass V₁ v - pmass V₂ v| + (1 / 2) * (pmass V₁ v - pmass V₂ v) := by
    intro v
    rcases le_total 0 (pmass V₁ v - pmass V₂ v) with h | h
    · rw [abs_of_nonneg h]; nlinarith [hG1 v]
    · rw [abs_of_nonpos h]; nlinarith [hG0 v]
  have hs := sum_le_sum fun v (_ : v ∈ univ) => key v
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, h1, h2] at hs
  simp only [sub_mul, sum_sub_distrib] at hs
  unfold sd
  linarith

/-- Averaging over fibres preserves the total. -/
lemma sum_fiber_avg {A B : Type*} [Fintype A] [DecidableEq B] (h : A → B) (F : A → ℝ) :
    ∑ x, (∑ x' ∈ univ.filter (fun x' => h x' = h x), F x') /
      (#(univ.filter fun x' => h x' = h x) : ℝ) = ∑ x, F x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := univ.image h)
    (fun x _ => mem_image_of_mem h (mem_univ x))]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := univ.image h)
    (fun x _ => mem_image_of_mem h (mem_univ x))]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨x0, -, rfl⟩ := mem_image.1 hb
  have hne : (#(univ.filter fun x' => h x' = h x0) : ℝ) ≠ 0 := by
    have : x0 ∈ univ.filter fun x' => h x' = h x0 := by simp
    exact_mod_cast (card_pos.2 ⟨x0, this⟩).ne'
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  field_simp

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

lemma binEntropy_min (r : ℝ) : binEntropy r = binEntropy (min r (1 - r)) := by
  rcases le_total r (1 - r) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, binEntropy_one_sub]

/-- Fano's inequality for a bit, with the Bayes error bounded by `e ≤ 1/2`. -/
lemma fano_bit [Nonempty Ω] {β : Type*} [Fintype β] (X : Ω → Bool) (Y : Ω → β) {e : ℝ}
    (he : ∑ y, min (pmass (fun ω => (X ω, Y ω)) (true, y))
      (pmass (fun ω => (X ω, Y ω)) (false, y)) ≤ e) (he2 : e ≤ 1 / 2) :
    Hn (fun ω => (X ω, Y ω)) - Hn Y ≤ binEntropy e := by
  set Pt : β → ℝ := fun y => pmass (fun ω => (X ω, Y ω)) (true, y) with hPt
  set Pf : β → ℝ := fun y => pmass (fun ω => (X ω, Y ω)) (false, y) with hPf
  have hPy : ∀ y, pmass Y y = Pt y + Pf y := fun y => by
    rw [← sum_pmass_pair' X Y y, Fintype.sum_bool]
  have ht0 : ∀ y, 0 ≤ Pt y := fun y => pmass_nonneg _ _
  have hf0 : ∀ y, 0 ≤ Pf y := fun y => pmass_nonneg _ _
  -- rewrite the conditional entropy
  have hcond : Hn (fun ω => (X ω, Y ω)) - Hn Y =
      ∑ y, pmass Y y * binEntropy (min (Pt y) (Pf y) / pmass Y y) := by
    unfold Hn
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [hPy y]
    change negMulLog (Pt y) + negMulLog (Pf y) - negMulLog (Pt y + Pf y) = _
    rcases (add_nonneg (ht0 y) (hf0 y)).lt_or_eq with hpos | hzero
    · set s := Pt y + Pf y
      have hr : min (Pt y) (Pf y) / s = min (Pt y / s) (1 - Pt y / s) := by
        rw [show 1 - Pt y / s = Pf y / s by field_simp; ring, min_div_div_right hpos.le]
      rw [hr, ← binEntropy_min]
      have e1 : Pt y = s * (Pt y / s) := by field_simp
      have e2 : Pf y = s * (1 - Pt y / s) := by field_simp; ring
      conv_lhs => rw [e1, e2]
      rw [negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    · have h1 : Pt y = 0 := by linarith [ht0 y, hf0 y]
      have h2 : Pf y = 0 := by linarith [ht0 y, hf0 y]
      rw [h1, h2]; simp
  rw [hcond]
  -- Jensen
  have hw1 : ∑ y, pmass Y y = 1 := sum_pmass Y
  have hJ := (strictConcave_binEntropy.concaveOn).le_map_sum (t := univ)
    (w := fun y => pmass Y y) (p := fun y => min (Pt y) (Pf y) / pmass Y y)
    (fun y _ => pmass_nonneg _ _) hw1 (fun y _ => by
      refine ⟨div_nonneg (le_min (ht0 y) (hf0 y)) (pmass_nonneg _ _), ?_⟩
      rcases (pmass_nonneg Y y).lt_or_eq with hp | hp
      · rw [div_le_one hp, hPy]; linarith [min_le_left (Pt y) (Pf y), hf0 y]
      · rw [← hp, div_zero]; norm_num)
  simp only [smul_eq_mul] at hJ
  have hm : ∑ y, pmass Y y * (min (Pt y) (Pf y) / pmass Y y) = ∑ y, min (Pt y) (Pf y) := by
    refine sum_congr rfl fun y _ => ?_
    rcases (pmass_nonneg Y y).lt_or_eq with hp | hp
    · field_simp
    · have : Pt y + Pf y = 0 := by rw [← hPy]; exact hp.symm
      have h1 : Pt y = 0 := by linarith [ht0 y, hf0 y]
      rw [← hp, h1]; simp [hf0 y]
  rw [hm] at hJ
  refine hJ.trans (binEntropy_mono (sum_nonneg fun y _ => le_min (ht0 y) (hf0 y)) he he2)

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

lemma card_filter_univ_iff {α : Type*} [Fintype α] (p : α → Prop) (t : Finset α)
    {hp : DecidablePred p} (h : ∀ x, p x ↔ x ∈ t) :
    #(@filter α p hp univ) = #t := by
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and, h]

/-- Conditional subadditivity over the coordinates of a bit string. -/
lemma Hn_cond_le_sum_coords {β : Type*} [Fintype β] (Y : Ω → β) :
    ∀ {N : ℕ} (X : Ω → Fin N → Bool),
    Hn (fun ω => (X ω, Y ω)) - Hn Y ≤ ∑ j, (Hn (fun ω => (X ω j, Y ω)) - Hn Y)
  | 0, X => by
    have : Hn (fun ω => (X ω, Y ω)) = Hn Y :=
      Hn_congr_of_functions _ _ Prod.snd (fun y => ((Fin.elim0 : Fin 0 → Bool), y))
        (fun _ => rfl) (fun ω => by simp only [Prod.mk.injEq, and_true]; funext j; exact j.elim0)
    rw [this]; simp
  | N + 1, X => by
    have e : Hn (fun ω => (X ω, Y ω)) = Hn (fun ω => (X ω 0, Fin.tail (X ω), Y ω)) :=
      Hn_congr_of_functions _ _ (fun p => (p.1 0, Fin.tail p.1, p.2))
        (fun q => (Fin.cons q.1 q.2.1, q.2.2)) (fun _ => rfl) (fun ω => by simp)
    have hs := Hn_submod (fun ω => X ω 0) (fun ω => Fin.tail (X ω)) Y
    have ih := Hn_cond_le_sum_coords Y (fun ω => Fin.tail (X ω))
    rw [Fin.sum_univ_succ]
    simp only [Fin.tail] at ih
    linarith

/-- Entropy of independent components on a product space adds. -/
lemma Hn_indep {A B α β : Type*} [Fintype A] [Fintype B] [Fintype α] [Fintype β]
    (f : A → α) (g : B → β) :
    Hn (fun ω : A × B => (f ω.1, g ω.2)) = Hn (fun ω : A × B => f ω.1) +
      Hn (fun ω : A × B => g ω.2) := by
  have hp : ∀ a b, pmass (fun ω : A × B => (f ω.1, g ω.2)) (a, b) =
      pmass (fun ω : A × B => f ω.1) a * pmass (fun ω : A × B => g ω.2) b := by
    intro a b
    simp only [pmass_eq]
    rw [card_filter_univ_iff (fun ω : A × B => (f ω.1, g ω.2) = (a, b))
        ((univ.filter fun x => f x = a) ×ˢ (univ.filter fun y => g y = b))
        (fun ω => by simp [Prod.ext_iff]),
      card_filter_univ_iff (fun ω : A × B => f ω.1 = a)
        ((univ.filter fun x => f x = a) ×ˢ (univ : Finset B)) (fun ω => by simp),
      card_filter_univ_iff (fun ω : A × B => g ω.2 = b)
        ((univ : Finset A) ×ˢ (univ.filter fun y => g y = b)) (fun ω => by simp),
      card_product, card_product, card_product, Fintype.card_prod, card_univ, card_univ]
    rcases Nat.eq_zero_or_pos (Fintype.card A) with hA | hA
    · rw [hA]; simp
    rcases Nat.eq_zero_or_pos (Fintype.card B) with hB | hB
    · rw [hB]; simp
    push_cast
    field_simp
  have hsA : ∑ a, pmass (fun ω : A × B => f ω.1) a ≤ 1 := sum_pmass_le_one _
  unfold Hn
  rw [Fintype.sum_prod_type]
  simp only [hp, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
  rcases isEmpty_or_nonempty (A × B) with hE | hE
  · have zA : ∀ c, pmass (fun ω : A × B => f ω.1) c = 0 := fun _ => by
      unfold pmass prob; simp
    have zB : ∀ c, pmass (fun ω : A × B => g ω.2) c = 0 := fun _ => by
      unfold pmass prob; simp
    simp only [zA, zB, negMulLog_zero, sum_const_zero, zero_mul, add_zero]
  · rw [sum_pmass, sum_pmass, one_mul, one_mul, add_comm]

/-- Entropy of a uniform random string. -/
lemma Hn_uniform_bits {N : ℕ} {C : Type*} [Fintype C] [Nonempty C] :
    Hn (fun ω : (Fin N → Bool) × C => ω.1) = N * log 2 := by
  have hp : ∀ d : Fin N → Bool, pmass (fun ω : (Fin N → Bool) × C => ω.1) d = 1 / 2 ^ N := by
    intro d
    rw [pmass_eq, card_filter_univ_iff (fun ω : (Fin N → Bool) × C => ω.1 = d)
        (({d} : Finset (Fin N → Bool)) ×ˢ (univ : Finset C))
        (fun ω => by simp only [mem_product, mem_singleton, mem_univ, and_true]), card_product, card_singleton, card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    push_cast; field_simp
  unfold Hn
  simp only [hp, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, negMulLog, one_div, log_inv, log_pow]
  push_cast
  field_simp

/-- Entropy of a bit string of length `ℓ` is at most `ℓ log 2`. -/
lemma Hn_bits_le {ℓ : ℕ} (X : Ω → Fin ℓ → Bool) : Hn X ≤ ℓ * log 2 := by
  refine (Hn_le_log_card X).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rw [log_pow]

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

/-! ### Generic helpers -/

/-- Error probability of a randomized guess that outputs `true` with probability `t`, when the
true bit is `b`. -/
noncomputable def err (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

lemma err_nonneg (b : Bool) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ err b t := by
  unfold err; split_ifs <;> linarith

lemma err_le_one (b : Bool) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : err b t ≤ 1 := by
  unfold err; split_ifs <;> linarith

lemma avg_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ (∑ x ∈ s, f x) / #s :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ x, f x ≤ 1) :
    (∑ x ∈ s, f x) / #s ≤ 1 := by
  rcases Nat.eq_zero_or_pos #s with h0 | h0
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast h0)]
    calc ∑ x ∈ s, f x ≤ ∑ _x ∈ s, (1 : ℝ) := sum_le_sum fun x _ => h x
      _ = #s := by simp

lemma err_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (b : Bool) :
    err b ((∑ x ∈ s, f x) / #s) = (∑ x ∈ s, err b (f x)) / #s := by
  have hn : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  cases b
  · simp [err]
  · simp only [err, if_true]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    field_simp

lemma prob_le_one' {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : prob P ≤ 1 := by
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_le_univ _

lemma err_prob {C : Type*} [Fintype C] [Nonempty C] (g : C → Bool) (b : Bool) :
    err b (prob fun c => g c = true) = 1 - prob fun c => g c = b := by
  have h := sum_pmass g
  rw [Fintype.sum_bool] at h
  have ht : pmass g true = prob fun c => g c = true := rfl
  have hf : pmass g false = prob fun c => g c = false := rfl
  cases b <;> simp only [err] <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith

lemma prob_prod {A B : Type*} [Fintype A] [Fintype B] (P : A × B → Prop) :
    prob P = (∑ a, prob fun b => P (a, b)) / Fintype.card A := by
  unfold prob
  rw [← sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card B : ℝ)]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  rw [card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

/-- A randomized guess bounds the Bayes error. -/
lemma sum_min_le_err {Ω β : Type*} [Fintype Ω] [Fintype β] [Nonempty Ω] (X : Ω → Bool)
    (Y : Ω → β) (c : β → ℝ) (hc0 : ∀ y, 0 ≤ c y) (hc1 : ∀ y, c y ≤ 1) :
    ∑ y, min (pmass (fun ω => (X ω, Y ω)) (true, y)) (pmass (fun ω => (X ω, Y ω)) (false, y)) ≤
      (∑ ω, err (X ω) (c (Y ω))) / Fintype.card Ω := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have e : ∑ ω, err (X ω) (c (Y ω)) = Fintype.card Ω *
      ∑ v, pmass (fun ω => (X ω, Y ω)) v * err v.1 (c v.2) :=
    sum_comp_eq_pmass (fun ω => (X ω, Y ω)) (fun p => err p.1 (c p.2))
  rw [e, mul_div_cancel_left₀ _ hΩ.ne', Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  simp only [err, if_true, Bool.false_eq_true, if_false]
  have h1 := min_le_left (pmass (fun ω => (X ω, Y ω)) (true, y))
    (pmass (fun ω => (X ω, Y ω)) (false, y))
  have h2 := min_le_right (pmass (fun ω => (X ω, Y ω)) (true, y))
    (pmass (fun ω => (X ω, Y ω)) (false, y))
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (hc1 y)),
    mul_le_mul_of_nonneg_right h2 (hc0 y)]

/-! ### The reconstruction kernel -/

namespace SplitScheme

variable {N M ℓ : ℕ} (S : SplitScheme N M ℓ)

/-- Probability (over decoding coins) that decoding index `i` outputs `true`, on key coins `ck`,
query coins `x = (kr, cq)` and answers `a`. -/
noncomputable def dtrue (i : Fin N) (ck : S.CK) (x : S.Kr × S.CQ) (a : Fin ℓ → Bool) : ℝ :=
  prob fun cd : S.CD => S.dec (S.keygen ck).1 (S.keygen ck).2 x.1
    (S.query (S.keygen ck).2 x.1 i x.2).2 i a cd = true

/-- Positions read by a query to `i` on key coins `ck` and query coins `x`. -/
def qpos (i : Fin N) (ck : S.CK) (x : S.Kr × S.CQ) : Fin ℓ → Fin M :=
  (S.query (S.keygen ck).2 x.1 i x.2).1

/-- The kernel: resample query coins consistent with the positions `q` for a query to `i`,
then decode with answers `a`. -/
noncomputable def cfun (i : Fin N) (ck : S.CK) (q : Fin ℓ → Fin M) (a : Fin ℓ → Bool) : ℝ :=
  (∑ x ∈ univ.filter (fun x => S.qpos i ck x = q), S.dtrue i ck x a) /
    #(univ.filter fun x => S.qpos i ck x = q)

lemma cfun_nonneg (i ck q a) : 0 ≤ S.cfun i ck q a :=
  avg_nonneg _ _ fun _ => prob_nonneg _

lemma cfun_le_one (i ck q a) : S.cfun i ck q a ≤ 1 :=
  avg_le_one _ _ fun _ => prob_le_one' _

/-- Loss of the kernel guess for `db i`, on key coins `ck` and positions `q`. -/
noncomputable def Lf (db : Fin N → Bool) (i : Fin N) (ck : S.CK) (q : Fin ℓ → Fin M) : ℝ :=
  err (db i) (S.cfun i ck q fun j => S.prep (S.keygen ck).1 db (q j))

lemma Lf_nonneg (db i ck q) : 0 ≤ S.Lf db i ck q :=
  err_nonneg _ (S.cfun_nonneg _ _ _ _) (S.cfun_le_one _ _ _ _)

lemma Lf_le_one (db i ck q) : S.Lf db i ck q ≤ 1 :=
  err_le_one _ (S.cfun_nonneg _ _ _ _) (S.cfun_le_one _ _ _ _)

/-- The loss averaged over key coins consistent with the public-key view. -/
noncomputable def ghat (db : Fin N → Bool) (i : Fin N)
    (v : S.Kq × (Fin M → Bool) × (Fin ℓ → Fin M)) : ℝ :=
  (∑ ck ∈ univ.filter (fun ck : S.CK =>
      ((S.keygen ck).2, S.prep (S.keygen ck).1 db) = (v.1, v.2.1)), S.Lf db i ck v.2.2) /
    #(univ.filter fun ck : S.CK => ((S.keygen ck).2, S.prep (S.keygen ck).1 db) = (v.1, v.2.1))

lemma ghat_nonneg (db i v) : 0 ≤ S.ghat db i v := avg_nonneg _ _ fun _ => S.Lf_nonneg _ _ _ _

lemma ghat_le_one (db i v) : S.ghat db i v ≤ 1 := avg_le_one _ _ fun _ => S.Lf_le_one _ _ _ _

/-- Step 1: the loss is a function of the public-key view, on average over key coins. -/
lemma sum_Lf_eq_ghat (db : Fin N → Bool) (i i' : Fin N) :
    ∑ w : S.CK × S.Kr × S.CQ, S.Lf db i w.1 (S.qpos i' w.1 w.2) =
      ∑ w : S.CK × S.Kr × S.CQ, S.ghat db i (S.pkView db i' w) := by
  rw [Fintype.sum_prod_type_right (fun w : S.CK × (S.Kr × S.CQ) => S.Lf db i w.1 (S.qpos i' w.1 w.2)),
    Fintype.sum_prod_type_right (fun w : S.CK × (S.Kr × S.CQ) => S.ghat db i (S.pkView db i' w))]
  refine sum_congr rfl fun x _ => ?_
  refine (sum_fiber_avg (fun ck : S.CK => ((S.keygen ck).2, S.prep (S.keygen ck).1 db))
    (fun ck => S.Lf db i ck (S.qpos i' ck x))).symm.trans (sum_congr rfl fun ck _ => ?_)
  unfold ghat pkView
  congr 1
  refine sum_congr rfl fun ck' hck' => ?_
  have h := (mem_filter.1 hck').2
  simp only [Prod.mk.injEq] at h
  simp only [qpos, h.1]

/-- Step 2: on queries to `i` itself, the kernel loss is the decoding error. -/
lemma sum_Lf_self [Nonempty S.CD] (db : Fin N → Bool) (i : Fin N) (ck : S.CK) :
    ∑ x : S.Kr × S.CQ, S.Lf db i ck (S.qpos i ck x) =
      ∑ x : S.Kr × S.CQ, (1 - prob fun cd : S.CD =>
        S.dec (S.keygen ck).1 (S.keygen ck).2 x.1 (S.query (S.keygen ck).2 x.1 i x.2).2 i
          (fun j => S.prep (S.keygen ck).1 db ((S.query (S.keygen ck).2 x.1 i x.2).1 j)) cd
          = db i) := by
  set F : S.Kr × S.CQ → ℝ := fun x => err (db i)
    (S.dtrue i ck x fun j => S.prep (S.keygen ck).1 db (S.qpos i ck x j)) with hF
  calc ∑ x : S.Kr × S.CQ, S.Lf db i ck (S.qpos i ck x)
      = ∑ x : S.Kr × S.CQ, (∑ x' ∈ univ.filter (fun x' => S.qpos i ck x' = S.qpos i ck x), F x') /
          (#(univ.filter fun x' => S.qpos i ck x' = S.qpos i ck x) : ℝ) := by
        refine sum_congr rfl fun x _ => ?_
        unfold Lf cfun
        rw [err_avg _ ⟨x, by simp⟩]
        congr 1
        refine sum_congr rfl fun x' hx' => ?_
        rw [hF]
        simp only
        rw [(mem_filter.1 hx').2]
    _ = ∑ x, F x := sum_fiber_avg _ _
    _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        rw [hF]
        unfold dtrue
        beta_reduce
        exact err_prob _ _

/-- Correctness bounds the kernel loss on queries to `i`. -/
lemma sum_Lf_self_le [Nonempty S.CK] [Nonempty S.Kr] [Nonempty S.CQ] [Nonempty S.CD] {ε : ℝ} (hc : S.Correct ε) (db : Fin N → Bool) (i : Fin N) :
    ∑ w : S.CK × S.Kr × S.CQ, S.Lf db i w.1 (S.qpos i w.1 w.2) ≤
      ε * Fintype.card (S.CK × S.Kr × S.CQ) := by
  have hcor := hc db i
  rw [Fintype.sum_prod_type]
  simp only [sum_Lf_self]
  simp only [prob_prod] at hcor
  simp only [Fintype.sum_prod_type, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, Fintype.card_prod, Nat.cast_mul]
  simp only [← sum_div, div_div] at hcor
  have hpos : (0 : ℝ) < Fintype.card S.CQ * Fintype.card S.Kr * Fintype.card S.CK := by
    have := (Fintype.card_pos : 0 < Fintype.card S.CQ)
    have := (Fintype.card_pos : 0 < Fintype.card S.Kr)
    have := (Fintype.card_pos : 0 < Fintype.card S.CK)
    positivity
  rw [le_div_iff₀ hpos] at hcor
  nlinarith [hcor]

/-- From a query to `i₀`, the kernel guesses `db i` with total error at most `ε + δ`. -/
lemma sum_Lf_le [Nonempty S.CK] [Nonempty S.Kr] [Nonempty S.CQ] [Nonempty S.CD] {ε δ : ℝ}
    (hc : S.Correct ε) (hs : S.PKSecure δ) (db : Fin N → Bool) (i₀ i : Fin N) :
    ∑ w : S.CK × S.Kr × S.CQ, S.Lf db i w.1 (S.qpos i₀ w.1 w.2) ≤
      (ε + δ) * Fintype.card (S.CK × S.Kr × S.CQ) := by
  have hW : (0 : ℝ) < Fintype.card (S.CK × S.Kr × S.CQ) := by exact_mod_cast Fintype.card_pos
  rw [S.sum_Lf_eq_ghat db i i₀, sum_comp_eq_pmass (S.pkView db i₀) (S.ghat db i)]
  have h1 := sum_pmass_mul_le_sd (S.pkView db i₀) (S.pkView db i) (S.ghat db i)
    (S.ghat_nonneg db i) (S.ghat_le_one db i)
  have h2 : (Fintype.card (S.CK × S.Kr × S.CQ) : ℝ) *
      ∑ v, pmass (S.pkView db i) v * S.ghat db i v ≤
      ε * Fintype.card (S.CK × S.Kr × S.CQ) := by
    rw [← sum_comp_eq_pmass (S.pkView db i) (S.ghat db i), ← S.sum_Lf_eq_ghat db i i]
    exact S.sum_Lf_self_le hc db i
  have h3 : sd (S.pkView db i₀) (S.pkView db i) ≤ δ := hs db i₀ i
  nlinarith [mul_le_mul_of_nonneg_left h1 hW.le, mul_le_mul_of_nonneg_left h3 hW.le]

/-- Coins of the reconstruction experiment: a uniform database and the scheme's coins. -/
abbrev Om := (Fin N → Bool) × (S.CK × S.Kr × S.CQ)

/-- Key coins together with the positions read by a query to `i₀`. -/
def Wf (i₀ : Fin N) (w : S.CK × S.Kr × S.CQ) : S.CK × (Fin ℓ → Fin M) :=
  (w.1, S.qpos i₀ w.1 w.2)

/-- What the reconstruction sees: key coins, positions read for `i₀`, and the bits read. -/
def Yf (i₀ : Fin N) (ω : S.Om) : (S.CK × (Fin ℓ → Fin M)) × (Fin ℓ → Bool) :=
  (S.Wf i₀ ω.2, fun j => S.prep (S.keygen ω.2.1).1 ω.1 (S.qpos i₀ ω.2.1 ω.2.2 j))

lemma bayes [Nonempty S.CK] [Nonempty S.Kr] [Nonempty S.CQ] [Nonempty S.CD] {ε δ : ℝ}
    (hc : S.Correct ε) (hs : S.PKSecure δ) (i₀ i : Fin N) :
    ∑ y, min (pmass (fun ω : S.Om => (ω.1 i, S.Yf i₀ ω)) (true, y))
      (pmass (fun ω : S.Om => (ω.1 i, S.Yf i₀ ω)) (false, y)) ≤ ε + δ := by
  refine (sum_min_le_err (fun ω : S.Om => ω.1 i) (S.Yf i₀)
    (fun y => S.cfun i y.1.1 y.1.2 y.2) (fun _ => S.cfun_nonneg _ _ _ _)
    (fun _ => S.cfun_le_one _ _ _ _)).trans ?_
  have hΩ : (0 : ℝ) < Fintype.card S.Om := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hΩ]
  calc ∑ ω : S.Om, err (ω.1 i) (S.cfun i (S.Yf i₀ ω).1.1 (S.Yf i₀ ω).1.2 (S.Yf i₀ ω).2)
      = ∑ db : Fin N → Bool, ∑ w : S.CK × S.Kr × S.CQ, S.Lf db i w.1 (S.qpos i₀ w.1 w.2) :=
        Fintype.sum_prod_type _
    _ ≤ ∑ _db : Fin N → Bool, (ε + δ) * (Fintype.card (S.CK × S.Kr × S.CQ) : ℝ) :=
        sum_le_sum fun db _ => S.sum_Lf_le hc hs db i₀ i
    _ = (ε + δ) * Fintype.card S.Om := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod (Fin N → Bool)]
        push_cast; ring

end SplitScheme

theorem pk_locality' {N M ℓ : ℕ} (S : SplitScheme N M ℓ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : ε + δ ≤ 1 / 2) (hc : S.Correct ε) (hs : S.PKSecure δ) :
    (1 - hb (ε + δ)) * N ≤ ℓ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨⟨ck0, kr0, cq0, cd0⟩⟩ : Nonempty (S.CK × S.Kr × S.CQ × S.CD) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hc (fun _ => false) i₀
    unfold prob at this
    rw [Fintype.card_eq_zero] at this
    simp at this
    linarith
  have : Nonempty S.CK := ⟨ck0⟩
  have : Nonempty S.Kr := ⟨kr0⟩
  have : Nonempty S.CQ := ⟨cq0⟩
  have : Nonempty S.CD := ⟨cd0⟩
  -- Fano for every coordinate
  have hf : ∀ i : Fin N, Hn (fun ω : S.Om => (ω.1 i, S.Yf i₀ ω)) - Hn (S.Yf i₀) ≤
      binEntropy (ε + δ) := fun i =>
    fano_bit (fun ω : S.Om => ω.1 i) (S.Yf i₀) (S.bayes hc hs i₀ i) h
  have hsum := Hn_cond_le_sum_coords (S.Yf i₀) (fun ω : S.Om => ω.1)
  have hsum' : ∑ i : Fin N, (Hn (fun ω : S.Om => (ω.1 i, S.Yf i₀ ω)) - Hn (S.Yf i₀)) ≤
      N * binEntropy (ε + δ) := by
    refine (sum_le_sum fun i _ => hf i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- H(DB, W) = N log 2 + H(W)
  have h1 : Hn (fun ω : S.Om => (ω.1, S.Wf i₀ ω.2)) =
      N * log 2 + Hn (fun ω : S.Om => S.Wf i₀ ω.2) := by
    have := Hn_indep (fun x : Fin N → Bool => x) (S.Wf i₀)
    beta_reduce at this
    rw [this, Hn_uniform_bits]
  have h2 : Hn (fun ω : S.Om => (ω.1, S.Wf i₀ ω.2)) ≤ Hn (fun ω : S.Om => (ω.1, S.Yf i₀ ω)) :=
    Hn_comp_le (fun ω : S.Om => (ω.1, S.Yf i₀ ω)) (fun p => (p.1, p.2.1))
  have h4 : Hn (S.Yf i₀) ≤ Hn (fun ω : S.Om => S.Wf i₀ ω.2) +
      Hn (fun ω : S.Om => (S.Yf i₀ ω).2) :=
    Hn_pair_le (fun ω : S.Om => S.Wf i₀ ω.2) (fun ω : S.Om => (S.Yf i₀ ω).2)
  have h5 := Hn_bits_le (fun ω : S.Om => (S.Yf i₀ ω).2)
  have hl : 0 < log 2 := log_pos one_lt_two
  have key : (N : ℝ) * log 2 ≤ ℓ * log 2 + N * binEntropy (ε + δ) := by linarith
  refine le_of_mul_le_mul_right ?_ hl
  have : (1 - hb (ε + δ)) * N * log 2 = N * log 2 - N * binEntropy (ε + δ) := by
    unfold hb; field_simp
  rw [this]; linarith

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-! ### Pushforwards of the uniform distribution -/

lemma pmass_equiv {Ω' α : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (X : Ω → α) (a : α) :
    pmass (X ∘ e) a = pmass X a := by
  rw [pmass_eq, pmass_eq, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (fun ω => by simp)

lemma Hn_equiv {Ω' α : Type*} [Fintype Ω'] [Fintype α] (e : Ω' ≃ Ω) (X : Ω → α) :
    Hn (X ∘ e) = Hn X := by
  unfold Hn; simp only [pmass_equiv]

lemma pmass_indep {A B α β : Type*} [Fintype A] [Fintype B] (f : A → α) (g : B → β)
    (a : α) (b : β) :
    pmass (fun ω : A × B => (f ω.1, g ω.2)) (a, b) = pmass f a * pmass g b := by
  simp only [pmass_eq]
  rw [card_filter_univ_iff (fun ω : A × B => (f ω.1, g ω.2) = (a, b))
      ((univ.filter fun x => f x = a) ×ˢ (univ.filter fun y => g y = b))
      (fun ω => by simp [Prod.ext_iff]), card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

lemma pmass_id {α : Type*} [Fintype α] (a : α) : pmass (fun x : α => x) a = 1 / Fintype.card α := by
  rw [pmass_eq, card_filter_univ_iff (fun x : α => x = a) {a} (fun x => by simp), card_singleton]
  simp

lemma pmass_fst {A B α : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → α) (a : α) :
    pmass (fun ω : A × B => f ω.1) a = pmass f a := by
  simp only [pmass_eq]
  rw [card_filter_univ_iff (fun ω : A × B => f ω.1 = a)
      ((univ.filter fun x => f x = a) ×ˢ (univ : Finset B)) (fun ω => by simp),
    card_product, Fintype.card_prod, card_univ]
  have : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  rw [mul_div_mul_right _ _ this]

/-- Splitting off one coordinate of a function on `Fin n`. -/
def splitEquiv {n : ℕ} (β : Type*) (j : Fin n) : (Fin n → β) ≃ β × ({i // i ≠ j} → β) where
  toFun m := (m j, fun i => m i)
  invFun p := fun i => if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv m := by
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i x
      have := x.2
      simp [this]

lemma pmass_eval {n : ℕ} {β : Type*} [Fintype β] [Nonempty β] (j : Fin n) (b : β) :
    pmass (fun f : Fin n → β => f j) b = 1 / Fintype.card β := by
  have h := pmass_equiv (splitEquiv β j) (fun p => p.1) b
  rw [pmass_fst (fun x : β => x) b, pmass_id] at h
  rw [← h]; rfl

/-- If `T` is uniform, then `f ∘ T` has the law of `f` under the uniform distribution. -/
lemma pmass_unif_push {Θ α : Type*} [Fintype Θ] (T : Ω → Θ)
    (hT : ∀ t, pmass T t = 1 / Fintype.card Θ) (f : Θ → α) (a : α) :
    pmass (fun ω => f (T ω)) a = pmass f a := by
  have h1 : pmass (fun ω => f (T ω)) a = ∑ t, prob (fun ω => f (T ω) = a ∧ T ω = t) :=
    (sum_prob_and _ T).symm
  have h2 : ∀ t, prob (fun ω => f (T ω) = a ∧ T ω = t) =
      if f t = a then 1 / (Fintype.card Θ : ℝ) else 0 := by
    intro t
    split_ifs with h
    · rw [← hT t]
      exact prob_congr fun ω => ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
    · rw [show (0 : ℝ) = prob (fun _ : Ω => False) by unfold prob; simp]
      exact prob_congr fun ω => ⟨fun h' => h (h'.2 ▸ h'.1), False.elim⟩
  rw [h1, sum_congr rfl fun t _ => h2 t, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, pmass_eq, mul_one_div]

/-- Law of a pair whose second component depends on the first coordinate. -/
lemma pmass_sec {A B γ : Type*} [Fintype A] [Fintype B] (G : A → B → γ) (a : A) (v : γ) :
    pmass (fun ω : A × B => (ω.1, G ω.1 ω.2)) (a, v) = pmass (G a) v / Fintype.card A := by
  simp only [pmass_eq]
  rw [card_filter_univ_iff (fun ω : A × B => (ω.1, G ω.1 ω.2) = (a, v))
      (({a} : Finset A) ×ˢ (univ.filter fun y => G a y = v))
      (fun ω => by
        obtain ⟨x, y⟩ := ω
        simp only [Prod.mk.injEq, mem_product, mem_singleton, mem_filter, mem_univ, true_and]
        constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩),
    card_product, card_singleton, Fintype.card_prod]
  push_cast
  rw [one_mul, div_div, mul_comm (Fintype.card B : ℝ)]

lemma pmass_sec' {A B γ : Type*} [Fintype A] [Fintype B] (G : A → B → γ) (a : A) (v : γ) :
    pmass (fun ω : A × B => (G ω.1 ω.2, ω.1)) (v, a) = pmass (G a) v / Fintype.card A := by
  rw [← pmass_sec]
  exact prob_congr fun ω => by simp only [Prod.mk.injEq]; tauto

/-! ### Mutual information with a uniform bit is at most the statistical distance -/

lemma log_one_add_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t * log 2 ≤ log (1 + t) := by
  have := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul] at this
  rw [log_one, mul_zero, zero_add, show (1 - t) * 1 + t * 2 = 1 + t by ring] at this
  exact this

lemma js_point_aux {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ((x + y) / 2 - |x - y| / 2) * log 2 ≤
      negMulLog (x / 2) + negMulLog (y / 2) - negMulLog (x / 2 + y / 2) := by
  rw [abs_of_nonpos (by linarith)]
  rcases hx.lt_or_eq with hx | rfl
  · have hy : 0 < y := by linarith
    have hl2 : 0 < log 2 := log_pos one_lt_two
    have L1 : log 2 + log (x / 2) ≤ log (x / 2 + y / 2) := by
      rw [← log_mul (by norm_num) (by positivity)]
      exact log_le_log (by positivity) (by linarith)
    have L2 : x / y * log 2 ≤ log (x / 2 + y / 2) - log (y / 2) := by
      rw [← log_div (by positivity) (by positivity)]
      have : (x / 2 + y / 2) / (y / 2) = 1 + x / y := by field_simp; ring
      rw [this]
      exact log_one_add_ge (by positivity) (by rw [div_le_one hy]; exact hxy)
    simp only [negMulLog]
    have e : y / 2 * (x / y * log 2) = x / 2 * log 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left L1 (by positivity : (0 : ℝ) ≤ x / 2),
      mul_le_mul_of_nonneg_left L2 (by positivity : (0 : ℝ) ≤ y / 2)]
  · simp

lemma js_point {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x + y) / 2 - |x - y| / 2) * log 2 ≤
      negMulLog (x / 2) + negMulLog (y / 2) - negMulLog (x / 2 + y / 2) := by
  rcases le_total x y with h | h
  · exact js_point_aux hx h
  · have := js_point_aux hy h
    rw [add_comm y x, abs_sub_comm y x, add_comm (y / 2) (x / 2)] at this
    linarith

/-- For a uniform bit `b` and `Z = Z_b(a)`, `I(b; Z) ≤ SD(Z_0, Z_1)` (in bits). -/
lemma js_le_sd {A γ : Type*} [Fintype A] [Fintype γ] [Nonempty A] (Z : Bool → A → γ) :
    log 2 - sd (Z false) (Z true) * log 2 ≤
      Hn (fun ω : Bool × A => (ω.1, Z ω.1 ω.2)) - Hn (fun ω : Bool × A => Z ω.1 ω.2) := by
  have hp : ∀ b z, pmass (fun ω : Bool × A => (ω.1, Z ω.1 ω.2)) (b, z) = pmass (Z b) z / 2 := by
    intro b z; rw [pmass_sec, Fintype.card_bool]; norm_num
  have hm : ∀ z, pmass (fun ω : Bool × A => Z ω.1 ω.2) z =
      pmass (Z false) z / 2 + pmass (Z true) z / 2 := by
    intro z
    rw [← sum_pmass_pair' (fun ω : Bool × A => ω.1) (fun ω => Z ω.1 ω.2) z, Fintype.sum_bool,
      hp, hp, add_comm]
  unfold Hn
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hp, hm]
  have hs := sum_le_sum fun z (_ : z ∈ univ) =>
    js_point (pmass_nonneg (Z false) z) (pmass_nonneg (Z true) z)
  rw [← sum_mul, sum_sub_distrib, ← sum_div, ← sum_div, sum_add_distrib, sum_pmass, sum_pmass,
    sum_sub_distrib, sum_add_distrib] at hs
  unfold sd
  linarith

/-- Statistical distance of a mixture tagged by its mixing coordinate. -/
lemma sd_mix {A₁ A₂ γ : Type*} [Fintype A₁] [Fintype A₂] [Fintype γ] (F : Bool → A₁ → A₂ → γ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ a, sd (F false a) (F true a) ≤ δ) :
    sd (fun x : A₁ × A₂ => (F false x.1 x.2, x.1)) (fun x : A₁ × A₂ => (F true x.1 x.2, x.1)) ≤
      δ := by
  unfold sd
  rw [Fintype.sum_prod_type]
  simp only [pmass_sec']
  rw [sum_comm]
  have e : ∀ a c, |pmass (F false a) c / Fintype.card A₁ - pmass (F true a) c / Fintype.card A₁| =
      |pmass (F false a) c - pmass (F true a) c| / Fintype.card A₁ := by
    intro a c; rw [← sub_div, abs_div, Nat.abs_cast]
  simp only [e, ← sum_div]
  rcases Nat.eq_zero_or_pos (Fintype.card A₁) with h0 | h0
  · simp [h0, hδ]
  · have hc : (0 : ℝ) < Fintype.card A₁ := by exact_mod_cast h0
    calc 1 / 2 * ((∑ a, ∑ c, |pmass (F false a) c - pmass (F true a) c|) / Fintype.card A₁)
        = (∑ a, sd (F false a) (F true a)) / Fintype.card A₁ := by
          unfold sd; rw [← mul_sum]; ring
      _ ≤ (∑ _a : A₁, δ) / Fintype.card A₁ := by gcongr with a; exact h a
      _ = δ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp


/-! ### A lower bound on conditional entropy by leave-one-out terms -/

lemma update_zero_eq_cons {n : ℕ} (x : Fin (n + 1) → Bool) (b : Bool) :
    Function.update x 0 b = Fin.cons b (Fin.tail x) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · simp [Fin.tail, Function.update_of_ne (Fin.succ_ne_zero k)]

/-- `H(X | Y) ≥ ∑_j H(X_j | Y, X_{-j})`, written with `X_{-j}` as `X` with coordinate `j` reset. -/
theorem Hn_cond_ge_sum_coords {β : Type*} [Fintype β] :
    ∀ {n : ℕ} (X : Ω → Fin n → Bool) (Y : Ω → β),
    ∑ j, (Hn (fun ω => (X ω, Y ω)) - Hn (fun ω => (Function.update (X ω) j false, Y ω))) ≤
      Hn (fun ω => (X ω, Y ω)) - Hn Y
  | 0, X, Y => by
    simp only [univ_eq_empty, sum_empty]
    linarith [Hn_le_pair' X Y]
  | n + 1, X, Y => by
    have ih := Hn_cond_ge_sum_coords (fun ω => Fin.tail (X ω)) (fun ω => (X ω 0, Y ω))
    have eA : Hn (fun ω => (X ω, Y ω)) = Hn (fun ω => (Fin.tail (X ω), (X ω 0, Y ω))) :=
      Hn_congr_of_functions _ _ (fun p => (Fin.tail p.1, (p.1 0, p.2)))
        (fun q => (Fin.cons q.2.1 q.1, q.2.2)) (fun _ => rfl)
        (fun ω => by simp only [Fin.cons_self_tail])
    have e0 : Hn (fun ω => (Function.update (X ω) 0 false, Y ω)) =
        Hn (fun ω => (Fin.tail (X ω), Y ω)) :=
      Hn_congr_of_functions _ _ (fun p => (Fin.tail p.1, p.2)) (fun q => (Fin.cons false q.1, q.2))
        (fun ω => by simp only [Fin.tail_update_zero])
        (fun ω => by simp only [update_zero_eq_cons])
    have es : ∀ j : Fin n, Hn (fun ω => (Function.update (X ω) j.succ false, Y ω)) =
        Hn (fun ω => (Function.update (Fin.tail (X ω)) j false, (X ω 0, Y ω))) := fun j =>
      Hn_congr_of_functions _ _ (fun p => (Fin.tail p.1, (p.1 0, p.2)))
        (fun q => (Fin.cons q.2.1 q.1, q.2.2))
        (fun ω => by
          simp only [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm])
        (fun ω => by simp only [Fin.cons_update, Fin.cons_self_tail])
    have hsub := Hn_submod (fun ω => X ω 0) (fun ω => Fin.tail (X ω)) Y
    have eB : Hn (fun ω => (X ω 0, Fin.tail (X ω), Y ω)) = Hn (fun ω => (X ω, Y ω)) :=
      Hn_congr_of_functions _ _ (fun p => (Fin.cons p.1 p.2.1, p.2.2))
        (fun q => (q.1 0, Fin.tail q.1, q.2)) (fun ω => by simp only [Fin.cons_self_tail])
        (fun _ => rfl)
    rw [Fin.sum_univ_succ]
    simp only [es, e0]
    rw [← eA] at ih
    linarith

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

lemma prob_eq_pmass (P : Ω → Prop) : prob P = pmass (fun ω => decide (P ω)) true :=
  prob_congr fun ω => by simp

lemma prob_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (P : Ω → Prop) :
    prob (fun ω' => P (e ω')) = prob P := by
  rw [prob_eq_pmass, prob_eq_pmass]
  exact pmass_equiv e (fun ω => decide (P ω)) true

lemma prob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h ω hω

lemma prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (P : A → Prop) :
    prob (fun ω : A × B => P ω.1) = prob P := by
  rw [prob_eq_pmass, prob_eq_pmass]
  exact pmass_fst (fun a => decide (P a)) true

lemma prob_and_indep {A B : Type*} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    prob (fun ω : A × B => P ω.1 ∧ Q ω.2) = prob P * prob Q := by
  rw [prob_eq_pmass P, prob_eq_pmass Q, ← pmass_indep]
  exact prob_congr fun ω => by simp

lemma prob_not [Nonempty Ω] (P : Ω → Prop) : prob (fun ω => ¬ P ω) = 1 - prob P := by
  have h := sum_pmass (fun ω => decide (P ω))
  rw [Fintype.sum_bool] at h
  rw [prob_eq_pmass P]
  have : prob (fun ω => ¬ P ω) = pmass (fun ω => decide (P ω)) false :=
    prob_congr fun ω => by simp
  rw [this]; linarith

lemma prob_le_and_not (P Q : Ω → Prop) : prob P ≤ prob (fun ω => P ω ∧ ¬ Q ω) + prob Q := by
  unfold prob
  rw [← add_div]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · simp [h0]
  · gcongr
    have : univ.filter P ⊆ univ.filter (fun ω => P ω ∧ ¬ Q ω) ∪ univ.filter Q := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
      tauto
    norm_cast
    have h := (card_le_card this).trans (card_union_le _ _)
    convert h using 3 <;> first | rfl | (ext; simp)

lemma prob_exists_le {ι : Type*} (s : Finset ι) (E : ι → Ω → Prop) :
    prob (fun ω => ∃ z ∈ s, E z ω) ≤ ∑ z ∈ s, prob (E z) := by
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | insert a s ha ih =>
    rw [sum_insert ha]
    have h1 := prob_le_and_not (fun ω => ∃ z ∈ insert a s, E z ω) (E a)
    have h2 : prob (fun ω => (∃ z ∈ insert a s, E z ω) ∧ ¬ E a ω) ≤
        prob (fun ω => ∃ z ∈ s, E z ω) := prob_mono fun ω ⟨⟨z, hz, hE⟩, hna⟩ => by
      rcases mem_insert.1 hz with rfl | hz
      · exact absurd hE hna
      · exact ⟨z, hz, hE⟩
    linarith

lemma prob_forall_pi {C : Type*} [Fintype C] (m : ℕ) (Q : C → Prop) :
    prob (fun f : Fin m → C => ∀ r, Q (f r)) = prob Q ^ m := by
  unfold prob
  rw [card_filter_univ_iff (fun f : Fin m → C => ∀ r, Q (f r))
    (Fintype.piFinset fun _ => univ.filter Q) (fun f => by simp [Fintype.mem_piFinset]),
    Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  rw [div_pow]

lemma prob_eval {n : ℕ} {X : Type*} [Fintype X] [Nonempty X] (i : Fin n) (P : X → Prop) :
    prob (fun e : Fin n → X => P (e i)) = prob P := by
  have h := prob_equiv (splitEquiv X i) (fun p => P p.1)
  rw [prob_fst] at h
  rw [← h]; rfl

lemma prob_le_of_prod {A B : Type*} [Fintype A] [Fintype B] (P : A × B → Prop) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, prob (fun b => P (a, b)) ≤ c) : prob P ≤ c := by
  rw [prob_prod]
  rcases Nat.eq_zero_or_pos (Fintype.card A) with h0 | h0
  · simp [h0, hc]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc ∑ a, prob (fun b => P (a, b)) ≤ ∑ _a : A, c := sum_le_sum fun a _ => h a
      _ = c * Fintype.card A := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- Data processing for statistical distance. -/
lemma sd_comp_le {Ω₁ Ω₂ α β : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β]
    (X : Ω₁ → α) (Y : Ω₂ → α) (g : α → β) :
    sd (fun ω => g (X ω)) (fun ω => g (Y ω)) ≤ sd X Y := by
  have hX : ∀ b, pmass (fun ω => g (X ω)) b = ∑ a ∈ univ.filter (fun a => g a = b), pmass X a := by
    intro b
    show prob (fun ω => g (X ω) = b) = _
    rw [← sum_prob_and (fun ω => g (X ω) = b) X]
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h
    · exact prob_congr fun ω => ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
    · rw [show (0 : ℝ) = prob (fun _ : Ω₁ => False) by unfold prob; simp]
      exact prob_congr fun ω => ⟨fun h' => h (h'.2 ▸ h'.1), False.elim⟩
  have hY : ∀ b, pmass (fun ω => g (Y ω)) b = ∑ a ∈ univ.filter (fun a => g a = b), pmass Y a := by
    intro b
    show prob (fun ω => g (Y ω) = b) = _
    rw [← sum_prob_and (fun ω => g (Y ω) = b) Y]
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h
    · exact prob_congr fun ω => ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
    · rw [show (0 : ℝ) = prob (fun _ : Ω₂ => False) by unfold prob; simp]
      exact prob_congr fun ω => ⟨fun h' => h (h'.2 ▸ h'.1), False.elim⟩
  unfold sd
  gcongr
  simp only [hX, hY, ← sum_sub_distrib]
  calc ∑ b, |∑ a ∈ univ.filter (fun a => g a = b), (pmass X a - pmass Y a)|
      ≤ ∑ b, ∑ a ∈ univ.filter (fun a => g a = b), |pmass X a - pmass Y a| :=
        sum_le_sum fun b _ => abs_sum_le_sum_abs _ _
    _ = ∑ a, |pmass X a - pmass Y a| :=
        sum_fiberwise_of_maps_to (fun a _ => mem_univ (g a)) _

lemma sd_equiv {Ω₁ Ω₂ Ω₁' Ω₂' α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₁'] [Fintype Ω₂']
    [Fintype α] (e₁ : Ω₁' ≃ Ω₁) (e₂ : Ω₂' ≃ Ω₂) (X : Ω₁ → α) (Y : Ω₂ → α) :
    sd (X ∘ e₁) (Y ∘ e₂) = sd X Y := by
  unfold sd; simp only [pmass_equiv]

lemma sd_congr_pmass {Ω₁ Ω₂ Ω₁' Ω₂' α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₁']
    [Fintype Ω₂'] [Fintype α] (X : Ω₁ → α) (Y : Ω₂ → α) (X' : Ω₁' → α) (Y' : Ω₂' → α)
    (hX : ∀ a, pmass X a = pmass X' a) (hY : ∀ a, pmass Y a = pmass Y' a) :
    sd X Y = sd X' Y' := by
  unfold sd; simp only [hX, hY]

/-- `p (1 - p)^m ≤ 1 / (m + 1)` on `[0, 1]`. -/
lemma heavy_hitter {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    p * (1 - p) ^ m ≤ 1 / (m + 1) := by
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ p by linarith) m
  have hq : (1 - p) ^ m * (1 + p) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hpos : (0 : ℝ) ≤ (1 - p) ^ m := pow_nonneg (by linarith) m
  have h2 : (1 - p) ^ m * (1 + m * p) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb hpos).trans hq
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 hpos, mul_nonneg (mul_nonneg h0 hpos) (Nat.cast_nonneg m)]

end CityLMW25

namespace CityLMW25
namespace OA

variable {X Y D Z α β : Type}

@[simp] lemma run_pure (O : X → Y) (a : α) : (pure a : OA X Y α).run O = a := rfl
@[simp] lemma run_query (O : X → Y) (x : X) (k : Y → OA X Y α) :
    (query x k).run O = (k (O x)).run O := rfl

lemma run_bind (O : X → Y) (A : OA X Y α) (f : α → OA X Y β) :
    (A.bind f).run O = (f (A.run O)).run O := by
  induction A with
  | pure a => rfl
  | query x k ih => exact ih (O x)

lemma run_inline (B : X → OA D Z Y) (R : D → Z) (A : OA X Y α) :
    (A.inline B).run R = A.run (fun x => (B x).run R) := by
  induction A with
  | pure a => rfl
  | query x k ih =>
    show ((B x).bind fun y => inline B (k y)).run R = _
    rw [run_bind]; exact ih _

lemma QB_mono {A : OA X Y α} {t t' : ℕ} (h : A.QB t) (ht : t ≤ t') : A.QB t' := by
  induction A generalizing t t' with
  | pure a => trivial
  | query x k ih =>
    cases t with
    | zero => exact absurd h (by simp [QB])
    | succ t =>
      obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
      exact fun y => ih y (h y) (by omega)

lemma QB_bind {A : OA X Y α} {f : α → OA X Y β} {s t : ℕ} (hA : A.QB s)
    (hf : ∀ a, (f a).QB t) : (A.bind f).QB (s + t) := by
  induction A generalizing s with
  | pure a => exact QB_mono (hf a) (by omega)
  | query x k ih =>
    cases s with
    | zero => exact absurd hA (by simp [QB])
    | succ s =>
      rw [show s + 1 + t = (s + t) + 1 by omega]
      exact fun y => ih y (hA y)

lemma QB_inline (B : X → OA D Z Y) {tB : ℕ} (hB : ∀ x, (B x).QB tB) {A : OA X Y α} {t : ℕ}
    (hA : A.QB t) : (A.inline B).QB (tB * t) := by
  induction A generalizing t with
  | pure a => trivial
  | query x k ih =>
    cases t with
    | zero => exact absurd hA (by simp [QB])
    | succ t =>
      show ((B x).bind fun y => inline B (k y)).QB (tB * (t + 1))
      rw [Nat.mul_succ, Nat.add_comm]
      exact QB_bind (hB x) fun y => ih y (hA y)

end OA

lemma srfOracle_run {D : Type} (R : D → Bool) : (fun x => (srfOracle D x).run R) = R := rfl

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

namespace OA

variable {X Y α : Type}

/-- The list of oracle queries made by `A` when run against `O`. -/
def trace (O : X → Y) : OA X Y α → List X
  | pure _ => []
  | query x k => x :: trace O (k (O x))

lemma trace_length_le {A : OA X Y α} {t : ℕ} (h : A.QB t) (O : X → Y) :
    (A.trace O).length ≤ t := by
  induction A generalizing t with
  | pure a => simp [trace]
  | query x k ih =>
    cases t with
    | zero => exact absurd h (by simp [QB])
    | succ t =>
      simp only [trace, List.length_cons]
      exact Nat.succ_le_succ (ih _ (h _))

lemma trace_nil_of_QB_zero {A : OA X Y α} (h : A.QB 0) (O : X → Y) : A.trace O = [] :=
  List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (trace_length_le h O))

/-- A run only depends on the oracle at the points it queries. -/
lemma agree {O₁ O₂ : X → Y} {A : OA X Y α} (h : ∀ z ∈ A.trace O₁, O₁ z = O₂ z) :
    A.trace O₂ = A.trace O₁ ∧ A.run O₂ = A.run O₁ := by
  induction A with
  | pure a => exact ⟨rfl, rfl⟩
  | query x k ih =>
    have hx : O₁ x = O₂ x := h x (by simp [trace])
    have ih' := ih (O₁ x) (fun z hz => h z (by simp [trace, hz]))
    show x :: trace O₂ (k (O₂ x)) = x :: trace O₁ (k (O₁ x)) ∧
      run O₂ (k (O₂ x)) = run O₁ (k (O₁ x))
    rw [← hx]
    exact ⟨by rw [ih'.1], ih'.2⟩

end OA

/-! ### The split-key scheme -/

/-- A table of `(point, value)` pairs from a list of points. -/
def tab {D : Type} (t : ℕ) (R : D → Bool) (l : List D) : Fin t → Option (D × Bool) :=
  fun e => (l[e.1]?).map fun z => (z, R z)

lemma tab_some {D : Type} {t : ℕ} {R : D → Bool} {l : List D} {e : Fin t} {z : D} {b : Bool}
    (h : tab t R l e = some (z, b)) : z ∈ l ∧ b = R z := by
  unfold tab at h
  rcases hl : l[e.1]? with _ | z'
  · simp [hl] at h
  · simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.mem_of_getElem? hl, rfl⟩

lemma tab_of_mem {D : Type} {t : ℕ} {R : D → Bool} {l : List D} (hl : l.length ≤ t) {z : D}
    (hz : z ∈ l) : ∃ e : Fin t, tab t R l e = some (z, R z) := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hz
  exact ⟨⟨n, by omega⟩, by simp [tab, List.getElem?_eq_getElem hn]⟩

namespace OScheme

variable {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D] (S : OScheme N M ℓ D Bool)

/-- Key-generation coins of the split scheme: the random function, `KeyGen`/`Prep` coins,
`m` emulation coins per index, and a one-time pad. -/
abbrev TCK (m : ℕ) := (D → Bool) × S.CK × S.CP × (Fin N → Fin m → S.CQ) × (Fin M → Bool)

/-- The query key: the SRF key and the tables of `R` on the recorded points. -/
abbrev TKq (tK tQ m : ℕ) :=
  S.K × (Fin tK → Option (D × Bool)) × (Fin N → Fin m → Fin tQ → Option (D × Bool))

/-- The SRF key computed from coins. -/
def kOf (F : D → Bool) (ck : S.CK) : S.K := (S.keygen ck).run F

/-- Points recorded during split key generation (key generation and all emulated queries). -/
def QS (F : D → Bool) (ck : S.CK) {m : ℕ} (emu : Fin N → Fin m → S.CQ) (z : D) : Prop :=
  z ∈ (S.keygen ck).trace F ∨ ∃ i r, z ∈ (S.query (S.kOf F ck) i (emu i r)).trace F

/-- Split key generation. -/
def tkeygen (tK tQ m : ℕ) (c : S.TCK m) : S.TCK m × S.TKq tK tQ m :=
  (c, (S.kOf c.1 c.2.1, tab tK c.1 ((S.keygen c.2.1).trace c.1),
    fun i r => tab tQ c.1 ((S.query (S.kOf c.1 c.2.1) i (c.2.2.2.1 i r)).trace c.1)))

/-- Membership in the recorded set, read off the tables. -/
def inQ {tK tQ m : ℕ} (kq : S.TKq tK tQ m) (z : D) : Prop :=
  (∃ e b, kq.2.1 e = some (z, b)) ∨ ∃ i r e b, kq.2.2 i r e = some (z, b)

/-- Recorded value `true`, read off the tables. -/
def valQ {tK tQ m : ℕ} (kq : S.TKq tK tQ m) (z : D) : Prop :=
  (∃ e, kq.2.1 e = some (z, true)) ∨ ∃ i r e, kq.2.2 i r e = some (z, true)

/-- The oracle used by split queries: recorded values on the recorded set, `kr` elsewhere. -/
noncomputable def Rtil {tK tQ m : ℕ} (kq : S.TKq tK tQ m) (kr : D → Bool) : D → Bool :=
  fun z => if S.inQ kq z then decide (S.valQ kq z) else kr z

lemma inQ_tkeygen {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) {m : ℕ} (c : S.TCK m) (z : D) :
    S.inQ (S.tkeygen tK tQ m c).2 z ↔ S.QS c.1 c.2.1 c.2.2.2.1 z := by
  unfold inQ QS tkeygen
  simp only
  constructor
  · rintro (⟨e, b, h⟩ | ⟨i, r, e, b, h⟩)
    · exact Or.inl (tab_some h).1
    · exact Or.inr ⟨i, r, (tab_some h).1⟩
  · rintro (h | ⟨i, r, h⟩)
    · obtain ⟨e, he⟩ := tab_of_mem (OA.trace_length_le (hq.1 _) _) h
      exact Or.inl ⟨e, _, he⟩
    · obtain ⟨e, he⟩ := tab_of_mem (OA.trace_length_le (hq.2.2 _ _ _) _) h
      exact Or.inr ⟨i, r, e, _, he⟩

lemma Rtil_tkeygen {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) {m : ℕ} (c : S.TCK m)
    (kr : D → Bool) (z : D) :
    S.Rtil (S.tkeygen tK tQ m c).2 kr z =
      if S.QS c.1 c.2.1 c.2.2.2.1 z then c.1 z else kr z := by
  unfold Rtil
  rw [if_congr (S.inQ_tkeygen hq c z) rfl rfl]
  split_ifs with h
  · have hv : S.valQ (S.tkeygen tK tQ m c).2 z ↔ c.1 z = true := by
      unfold valQ tkeygen
      simp only
      constructor
      · rintro (⟨e, he⟩ | ⟨i, r, e, he⟩)
        · exact ((tab_some he).2).symm
        · exact ((tab_some he).2).symm
      · intro hz
        rcases h with h | ⟨i, r, h⟩
        · obtain ⟨e, he⟩ := tab_of_mem (R := c.1) (OA.trace_length_le (hq.1 _) _) h
          rw [hz] at he; exact Or.inl ⟨e, he⟩
        · obtain ⟨e, he⟩ := tab_of_mem (R := c.1) (OA.trace_length_le (hq.2.2 _ _ _) _) h
          rw [hz] at he; exact Or.inr ⟨i, r, e, he⟩
    by_cases hz : c.1 z = true
    · simp [hz, hv.2 hz]
    · have : ¬ S.valQ (S.tkeygen tK tQ m c).2 z := fun h' => hz (hv.1 h')
      simp only [this, decide_false]
      cases h' : c.1 z <;> simp_all
  · rfl

/-- Stability of the recorded set: changing `F` off the recorded set changes nothing. -/
lemma QS_stable {F R : D → Bool} {ck : S.CK} {m : ℕ} {emu : Fin N → Fin m → S.CQ}
    (h : ∀ z, S.QS F ck emu z → R z = F z) :
    S.kOf R ck = S.kOf F ck ∧ ∀ z, S.QS R ck emu z ↔ S.QS F ck emu z := by
  have hk := OA.agree (A := S.keygen ck) (O₁ := F) (O₂ := R)
    (fun z hz => (h z (Or.inl hz)).symm)
  have hkey : S.kOf R ck = S.kOf F ck := hk.2
  refine ⟨hkey, fun z => ?_⟩
  unfold QS
  rw [hk.1, hkey]
  have he : ∀ i r, (S.query (S.kOf F ck) i (emu i r)).trace R =
      (S.query (S.kOf F ck) i (emu i r)).trace F := fun i r =>
    (OA.agree (fun z hz => (h z (Or.inr ⟨i, r, hz⟩)).symm)).1
  simp only [he]

end OScheme

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

namespace OScheme

variable {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D] (S : OScheme N M ℓ D Bool)

/-- The split-key scheme obtained from an SRF scheme (LMW25 §5.2, with the key-generation
queries also recorded in `sk_qry`). -/
noncomputable def splitT (tK tQ m : ℕ) : SplitScheme N M ℓ where
  Kp := S.TCK m
  Kq := S.TKq tK tQ m
  Kr := D → Bool
  St := S.St × List D × (Fin ℓ → Fin M)
  CK := S.TCK m
  CQ := S.CQ
  CD := S.CD
  keygen := S.tkeygen tK tQ m
  prep := fun kp db x =>
    xor ((S.prep (S.kOf kp.1 kp.2.1) db kp.2.2.1).run kp.1 x) (kp.2.2.2.2 x)
  query := fun kq kr i cq =>
    (((S.query kq.1 i cq).run (S.Rtil kq kr)).1,
      (((S.query kq.1 i cq).run (S.Rtil kq kr)).2, (S.query kq.1 i cq).trace (S.Rtil kq kr),
        ((S.query kq.1 i cq).run (S.Rtil kq kr)).1))
  dec := fun kp kq kr st i a cd =>
    (S.dec kq.1 st.1 i (fun j => xor (a j) (kp.2.2.2.2 (st.2.2 j))) cd).run
      (fun z => if z ∈ st.2.1 ∧ ¬ S.inQ kq z then kr z else kp.1 z)

lemma card_splitT_Kq (tK tQ m : ℕ) :
    Fintype.card (S.splitT tK tQ m).Kq =
      Fintype.card S.K * (2 * Fintype.card D + 1) ^ (tK + N * m * tQ) := by
  show Fintype.card (S.TKq tK tQ m) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
    Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, pow_add]
  ring_nf

/-! ### The resampling bijection -/

/-- `A` off `P`, `B` on `P`. -/
noncomputable def swapFun (P : D → Prop) (A B : D → Bool) : D → Bool := fun z => if P z then B z else A z

lemma swapFun_swapFun (P : D → Prop) (A B : D → Bool) :
    swapFun P (swapFun P A B) (swapFun P B A) = A := by
  funext z; unfold swapFun; split_ifs <;> rfl

/-- Points queried by the real query to `i` that were not recorded. -/
def sig {m : ℕ} (i : Fin N) (F : D → Bool) (ck : S.CK) (emu : Fin N → Fin m → S.CQ) (cq : S.CQ)
    (z : D) : Prop :=
  z ∈ (S.query (S.kOf F ck) i cq).trace F ∧ ¬ S.QS F ck emu z

/-- The split query oracle, in terms of the recorded set. -/
noncomputable def RtOf {m : ℕ} (R R' : D → Bool) (ck : S.CK) (emu : Fin N → Fin m → S.CQ) : D → Bool :=
  fun z => if S.QS R ck emu z then R z else R' z

/-- Points queried by the split query to `i` that were not recorded. -/
def tau {m : ℕ} (i : Fin N) (R : D → Bool) (ck : S.CK) (emu : Fin N → Fin m → S.CQ)
    (R' : D → Bool) (cq : S.CQ) (z : D) : Prop :=
  z ∈ (S.query (S.kOf R ck) i cq).trace (S.RtOf R R' ck emu) ∧ ¬ S.QS R ck emu z

lemma psi_facts {m : ℕ} (i : Fin N) (F G : D → Bool) (ck : S.CK) (emu : Fin N → Fin m → S.CQ)
    (cq : S.CQ) :
    S.kOf (swapFun (S.sig i F ck emu cq) F G) ck = S.kOf F ck ∧
    (∀ z, S.QS (swapFun (S.sig i F ck emu cq) F G) ck emu z ↔ S.QS F ck emu z) ∧
    (S.query (S.kOf F ck) i cq).trace
        (S.RtOf (swapFun (S.sig i F ck emu cq) F G) (swapFun (S.sig i F ck emu cq) G F) ck emu) =
      (S.query (S.kOf F ck) i cq).trace F ∧
    (S.query (S.kOf F ck) i cq).run
        (S.RtOf (swapFun (S.sig i F ck emu cq) F G) (swapFun (S.sig i F ck emu cq) G F) ck emu) =
      (S.query (S.kOf F ck) i cq).run F ∧
    S.tau i (swapFun (S.sig i F ck emu cq) F G) ck emu (swapFun (S.sig i F ck emu cq) G F) cq =
      S.sig i F ck emu cq := by
  set σ := S.sig i F ck emu cq with hσ
  have hoff : ∀ z, S.QS F ck emu z → swapFun σ F G z = F z := fun z hz => by
    unfold swapFun; rw [if_neg (fun h => h.2 hz)]
  obtain ⟨hk, hQ⟩ := S.QS_stable hoff
  have hag : ∀ z ∈ (S.query (S.kOf F ck) i cq).trace F,
      F z = S.RtOf (swapFun σ F G) (swapFun σ G F) ck emu z := by
    intro z hz
    unfold RtOf
    by_cases hQz : S.QS F ck emu z
    · rw [if_pos ((hQ z).2 hQz), hoff z hQz]
    · rw [if_neg (fun h => hQz ((hQ z).1 h))]
      unfold swapFun; rw [if_pos ⟨hz, hQz⟩]
  have ha := OA.agree hag
  refine ⟨hk, hQ, ha.1, ha.2, ?_⟩
  funext z
  unfold tau
  rw [hk, ha.1]
  apply propext
  rw [hQ z, hσ]
  rfl

lemma psiInv_facts {m : ℕ} (i : Fin N) (R R' : D → Bool) (ck : S.CK)
    (emu : Fin N → Fin m → S.CQ) (cq : S.CQ) :
    S.sig i (swapFun (S.tau i R ck emu R' cq) R R') ck emu cq = S.tau i R ck emu R' cq := by
  set τ := S.tau i R ck emu R' cq with hτ
  have hoff : ∀ z, S.QS R ck emu z → swapFun τ R R' z = R z := fun z hz => by
    unfold swapFun; rw [if_neg (fun h => h.2 hz)]
  obtain ⟨hk, hQ⟩ := S.QS_stable hoff
  have hag : ∀ z ∈ (S.query (S.kOf R ck) i cq).trace (S.RtOf R R' ck emu),
      S.RtOf R R' ck emu z = swapFun τ R R' z := by
    intro z hz
    unfold RtOf
    by_cases hQz : S.QS R ck emu z
    · rw [if_pos hQz, hoff z hQz]
    · rw [if_neg hQz]
      unfold swapFun; rw [if_pos ⟨hz, hQz⟩]
  have ha := OA.agree hag
  funext z
  unfold sig
  rw [hk, ha.1]
  apply propext
  rw [hQ z, hτ]
  rfl

/-- Coins of the correctness experiment of the split scheme. -/
abbrev OmC (m : ℕ) := S.TCK m × (D → Bool) × S.CQ × S.CD

/-- The resampling map `(F, G) ↦ (R, R')`. -/
noncomputable def psi {m : ℕ} (i : Fin N) (x : S.OmC m) : S.OmC m :=
  ((swapFun (S.sig i x.1.1 x.1.2.1 x.1.2.2.2.1 x.2.2.1) x.1.1 x.2.1, x.1.2),
    swapFun (S.sig i x.1.1 x.1.2.1 x.1.2.2.2.1 x.2.2.1) x.2.1 x.1.1, x.2.2)

noncomputable def psiInv {m : ℕ} (i : Fin N) (y : S.OmC m) : S.OmC m :=
  ((swapFun (S.tau i y.1.1 y.1.2.1 y.1.2.2.2.1 y.2.1 y.2.2.1) y.1.1 y.2.1, y.1.2),
    swapFun (S.tau i y.1.1 y.1.2.1 y.1.2.2.2.1 y.2.1 y.2.2.1) y.2.1 y.1.1, y.2.2)

noncomputable def psiEquiv {m : ℕ} (i : Fin N) : S.OmC m ≃ S.OmC m where
  toFun := S.psi i
  invFun := S.psiInv i
  left_inv x := by
    obtain ⟨⟨F, ck, cp, emu, pad⟩, G, cq, cd⟩ := x
    have h := (S.psi_facts i F G ck emu cq).2.2.2.2
    simp only [psi, psiInv, h, swapFun_swapFun]
  right_inv y := by
    obtain ⟨⟨R, ck, cp, emu, pad⟩, R', cq, cd⟩ := y
    have h := S.psiInv_facts i R R' ck emu cq
    simp only [psi, psiInv, h, swapFun_swapFun]


/-- Outside the bad event, the split scheme (at the resampled coins) decodes exactly like the
SRF scheme with oracle `F`. -/
lemma T_correct_of {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) {m : ℕ} (db : Fin N → Bool)
    (i : Fin N) (F G : D → Bool) (ck : S.CK) (cp : S.CP) (emu : Fin N → Fin m → S.CQ)
    (pad : Fin M → Bool) (cq : S.CQ) (cd : S.CD)
    (hA : (S.dec (S.kOf F ck) ((S.query (S.kOf F ck) i cq).run F).2 i
        (fun j => (S.prep (S.kOf F ck) db cp).run F (((S.query (S.kOf F ck) i cq).run F).1 j))
        cd).run F = db i)
    (hB : ∀ z ∈ (S.prep (S.kOf F ck) db cp).trace F, ¬ S.sig i F ck emu cq z) :
    let w := S.psi i ((F, ck, cp, emu, pad), G, cq, cd)
    let k := (S.splitT tK tQ m).keygen w.1
    let qs := (S.splitT tK tQ m).query k.2 w.2.1 i w.2.2.1
    (S.splitT tK tQ m).dec k.1 k.2 w.2.1 qs.2 i
      (fun j => (S.splitT tK tQ m).prep k.1 db (qs.1 j)) w.2.2.2 = db i := by
  intro w k qs
  obtain ⟨hk, hQ, htr, hrun, -⟩ := S.psi_facts i F G ck emu cq
  have hRt : S.Rtil (S.tkeygen tK tQ m (swapFun (S.sig i F ck emu cq) F G, ck, cp, emu, pad)).2
      (swapFun (S.sig i F ck emu cq) G F) =
      S.RtOf (swapFun (S.sig i F ck emu cq) F G) (swapFun (S.sig i F ck emu cq) G F) ck emu :=
    funext fun z => S.Rtil_tkeygen hq _ _ z
  have hO : (fun z => if z ∈ (S.query (S.kOf F ck) i cq).trace F ∧
      ¬ S.inQ (S.tkeygen tK tQ m (swapFun (S.sig i F ck emu cq) F G, ck, cp, emu, pad)).2 z
      then swapFun (S.sig i F ck emu cq) G F z else swapFun (S.sig i F ck emu cq) F G z) = F := by
    funext z
    rw [if_congr (and_congr Iff.rfl (not_congr ((S.inQ_tkeygen hq _ z).trans (hQ z)))) rfl rfl]
    split_ifs with h'
    · unfold swapFun; rw [if_pos (show S.sig i F ck emu cq z from h')]
    · unfold swapFun; rw [if_neg (show ¬ S.sig i F ck emu cq z from h')]
  have hprep : (S.prep (S.kOf F ck) db cp).run (swapFun (S.sig i F ck emu cq) F G) =
      (S.prep (S.kOf F ck) db cp).run F :=
    (OA.agree (O₁ := F) (O₂ := swapFun (S.sig i F ck emu cq) F G) fun z hz => by
      unfold swapFun; rw [if_neg (hB z hz)]).2
  have t1 : ∀ c : S.TCK m, (S.tkeygen tK tQ m c).1 = c := fun _ => rfl
  have t2 : ∀ c : S.TCK m, (S.tkeygen tK tQ m c).2.1 = S.kOf c.1 c.2.1 := fun _ => rfl
  simp only [w, k, qs, splitT, psi, t1, t2, hRt, hk, htr, hrun, hO, hprep, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]
  exact hA


/-- The heavy-hitter bound on the bad event, for fixed `R`, key coins and prep coins. -/
lemma bad_inner {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) {m : ℕ} [Nonempty S.CQ]
    (db : Fin N → Bool) (i : Fin N) (F : D → Bool) (ck : S.CK) (cp : S.CP) :
    prob (fun y : S.CQ × (Fin N → Fin m → S.CQ) =>
      ∃ z ∈ (S.prep (S.kOf F ck) db cp).trace F, S.sig i F ck y.2 y.1 z) ≤
      2 * tQ * tP / (m + 1) := by
  set k := S.kOf F ck
  set Pl := (S.prep k db cp).trace F
  set Tr : S.CQ → List D := fun c => (S.query k i c).trace F
  have h1 : prob (fun y : S.CQ × (Fin N → Fin m → S.CQ) =>
      ∃ z ∈ Pl, S.sig i F ck y.2 y.1 z) ≤
      prob (fun y : S.CQ × (Fin N → Fin m → S.CQ) =>
        ∃ z ∈ Pl.toFinset, z ∈ Tr y.1 ∧ ∀ r, z ∉ Tr (y.2 i r)) :=
    prob_mono fun y ⟨z, hz, hs⟩ => ⟨z, List.mem_toFinset.2 hz, hs.1, fun r hr =>
      hs.2 (Or.inr ⟨i, r, hr⟩)⟩
  have h2 := prob_exists_le Pl.toFinset (fun z (y : S.CQ × (Fin N → Fin m → S.CQ)) =>
    z ∈ Tr y.1 ∧ ∀ r, z ∉ Tr (y.2 i r))
  have h3 : ∀ z, prob (fun y : S.CQ × (Fin N → Fin m → S.CQ) =>
      z ∈ Tr y.1 ∧ ∀ r, z ∉ Tr (y.2 i r)) ≤ 2 * tQ / (m + 1) := by
    intro z
    rw [prob_and_indep (fun c => z ∈ Tr c) (fun e : Fin N → Fin m → S.CQ => ∀ r, z ∉ Tr (e i r)),
      prob_eval i (fun f : Fin m → S.CQ => ∀ r, z ∉ Tr (f r)),
      prob_forall_pi m (fun c => z ∉ Tr c), prob_not (fun c => z ∈ Tr c)]
    have hp0 := prob_nonneg (fun c => z ∈ Tr c)
    have hp1 := prob_le_one' (fun c => z ∈ Tr c)
    rcases Nat.eq_zero_or_pos tQ with h0 | h0
    · have : prob (fun c => z ∈ Tr c) = 0 := by
        rw [show (0 : ℝ) = prob (fun _ : S.CQ => False) by unfold prob; simp]
        refine prob_congr fun c => ⟨fun h => ?_, False.elim⟩
        have hnil := OA.trace_nil_of_QB_zero (h0 ▸ hq.2.2 k i c) F
        simp only [Tr, hnil, List.not_mem_nil] at h
      rw [this, h0]; simp
    · calc prob (fun c => z ∈ Tr c) * (1 - prob (fun c => z ∈ Tr c)) ^ m ≤ 1 / (m + 1) :=
            heavy_hitter hp0 hp1 m
        _ ≤ 2 * tQ / (m + 1) := by
            gcongr
            have : (1 : ℝ) ≤ tQ := by exact_mod_cast h0
            linarith
  have hcard : (Pl.toFinset.card : ℝ) ≤ tP := by
    exact_mod_cast (List.toFinset_card_le Pl).trans (OA.trace_length_le (hq.2.1 _ _ _) F)
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ ∑ _z ∈ Pl.toFinset, 2 * (tQ : ℝ) / (m + 1) := sum_le_sum fun z _ => h3 z
    _ = Pl.toFinset.card * (2 * tQ / (m + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ tP * (2 * tQ / (m + 1)) := by gcongr
    _ = 2 * tQ * tP / (m + 1) := by ring

/-- Correctness of the split scheme. -/
theorem splitT_correct {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) (m : ℕ) {ε : ℝ}
    (hc : S.Correct (srfOracle D) ε) :
    (S.splitT tK tQ m).Correct (ε + 2 * (tQ : ℝ) * tP / (m + 1)) := by
  intro db i
  by_cases hε : 1 ≤ ε + 2 * (tQ : ℝ) * tP / (m + 1)
  · exact (by linarith : 1 - (ε + 2 * (tQ : ℝ) * tP / (m + 1)) ≤ 0).trans (prob_nonneg _)
  push Not at hε
  have hb0 : (0 : ℝ) ≤ 2 * (tQ : ℝ) * tP / (m + 1) := by positivity
  -- the SRF coin space is nonempty
  obtain ⟨⟨F0, ck0, cp0, cq0, cd0⟩⟩ : Nonempty ((D → Bool) × S.CK × S.CP × S.CQ × S.CD) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hc db i
    unfold prob at this
    rw [Fintype.card_eq_zero] at this
    simp at this
    linarith
  have : Nonempty S.CQ := ⟨cq0⟩
  have : Nonempty S.CD := ⟨cd0⟩
  -- the event of the split scheme, pulled back along the resampling bijection
  set A : S.OmC m → Prop := fun x =>
    (S.dec (S.kOf x.1.1 x.1.2.1) ((S.query (S.kOf x.1.1 x.1.2.1) i x.2.2.1).run x.1.1).2 i
      (fun j => (S.prep (S.kOf x.1.1 x.1.2.1) db x.1.2.2.1).run x.1.1
        (((S.query (S.kOf x.1.1 x.1.2.1) i x.2.2.1).run x.1.1).1 j)) x.2.2.2).run x.1.1 = db i
    with hA
  set B : S.OmC m → Prop := fun x =>
    ∃ z ∈ (S.prep (S.kOf x.1.1 x.1.2.1) db x.1.2.2.1).trace x.1.1,
      S.sig i x.1.1 x.1.2.1 x.1.2.2.2.1 x.2.2.1 z with hB
  set Tp : S.OmC m → Prop := fun w =>
    let k := (S.splitT tK tQ m).keygen w.1
    let qs := (S.splitT tK tQ m).query k.2 w.2.1 i w.2.2.1
    (S.splitT tK tQ m).dec k.1 k.2 w.2.1 qs.2 i
      (fun j => (S.splitT tK tQ m).prep k.1 db (qs.1 j)) w.2.2.2 = db i with hTp
  have hstep : prob (fun x : S.OmC m => A x ∧ ¬ B x) ≤ prob Tp := by
    calc prob (fun x : S.OmC m => A x ∧ ¬ B x)
        ≤ prob (fun x : S.OmC m => Tp (S.psiEquiv i x)) := prob_mono fun x hx => by
          obtain ⟨⟨F, ck, cp, emu, pad⟩, G, cq, cd⟩ := x
          exact S.T_correct_of hq db i F G ck cp emu pad cq cd hx.1
            (fun z hz hs => hx.2 ⟨z, hz, hs⟩)
      _ = prob Tp := prob_equiv _ Tp
  -- `A` has the law of SRF correctness
  have hAprob : 1 - ε ≤ prob A := by
    let e : S.OmC m ≃ ((D → Bool) × S.CK × S.CP × S.CQ × S.CD) ×
        ((Fin N → Fin m → S.CQ) × (Fin M → Bool) × (D → Bool)) :=
      { toFun := fun x => ((x.1.1, x.1.2.1, x.1.2.2.1, x.2.2.1, x.2.2.2),
          (x.1.2.2.2.1, x.1.2.2.2.2, x.2.1))
        invFun := fun y => ((y.1.1, y.1.2.1, y.1.2.2.1, y.2.1, y.2.2.1), y.2.2.2, y.1.2.2.2.1,
          y.1.2.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := prob_equiv e.symm A
    have h2 := prob_fst (B := (Fin N → Fin m → S.CQ) × (Fin M → Bool) × (D → Bool))
      (fun w : (D → Bool) × S.CK × S.CP × S.CQ × S.CD =>
        (S.dec (S.kOf w.1 w.2.1) ((S.query (S.kOf w.1 w.2.1) i w.2.2.2.1).run w.1).2 i
          (fun j => (S.prep (S.kOf w.1 w.2.1) db w.2.2.1).run w.1
            (((S.query (S.kOf w.1 w.2.1) i w.2.2.2.1).run w.1).1 j)) w.2.2.2.2).run w.1 = db i)
    rw [← h]
    refine (hc db i).trans (le_of_eq ?_)
    exact h2.symm
  have hBprob : prob B ≤ 2 * (tQ : ℝ) * tP / (m + 1) := by
    let e : S.OmC m ≃ ((D → Bool) × S.CK × S.CP) ×
        ((S.CQ × (Fin N → Fin m → S.CQ)) × ((Fin M → Bool) × (D → Bool) × S.CD)) :=
      { toFun := fun x => ((x.1.1, x.1.2.1, x.1.2.2.1),
          ((x.2.2.1, x.1.2.2.2.1), (x.1.2.2.2.2, x.2.1, x.2.2.2)))
        invFun := fun y => ((y.1.1, y.1.2.1, y.1.2.2, y.2.1.2, y.2.2.1), y.2.2.2.1, y.2.1.1,
          y.2.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← prob_equiv e.symm B]
    refine prob_le_of_prod _ hb0 fun a => ?_
    have h2 := prob_fst (B := (Fin M → Bool) × (D → Bool) × S.CD)
      (fun y : S.CQ × (Fin N → Fin m → S.CQ) =>
        ∃ z ∈ (S.prep (S.kOf a.1 a.2.1) db a.2.2).trace a.1, S.sig i a.1 a.2.1 y.2 y.1 z)
    exact (le_of_eq h2).trans (S.bad_inner hq db i a.1 a.2.1 a.2.2)
  have := prob_le_and_not A B
  show 1 - (ε + 2 * (tQ : ℝ) * tP / (m + 1)) ≤ prob Tp
  linarith

end OScheme

end CityLMW25

namespace CityLMW25

open Real Finset
open scoped Classical

namespace OScheme

variable {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D] (S : OScheme N M ℓ D Bool)

/-- Coins of the security experiment of the split scheme. -/
abbrev OmS (m Bq : ℕ) := S.TCK m × (D → Bool) × (Fin Bq → S.CQ)

/-- Positions read by `Bq` queries of the SRF scheme with oracle `F`. -/
def Yf (F : D → Bool) (ck : S.CK) {Bq : ℕ} (u : Fin Bq → Fin N) (cqs : Fin Bq → S.CQ) :
    Fin Bq → Fin ℓ → Fin M :=
  fun j => ((S.query (S.kOf F ck) (u j) (cqs j)).run F).1

/-- Resampling outside the recorded set: `(F, H) ↦ (R, R')`. -/
noncomputable def psiS {m Bq : ℕ} (x : S.OmS m Bq) : S.OmS m Bq :=
  ((swapFun (fun z => ¬ S.QS x.1.1 x.1.2.1 x.1.2.2.2.1 z) x.1.1 x.2.1, x.1.2),
    swapFun (fun z => ¬ S.QS x.1.1 x.1.2.1 x.1.2.2.2.1 z) x.2.1 x.1.1, x.2.2)

lemma psiS_QS {m : ℕ} (F H : D → Bool) (ck : S.CK) (emu : Fin N → Fin m → S.CQ) :
    S.kOf (swapFun (fun z => ¬ S.QS F ck emu z) F H) ck = S.kOf F ck ∧
    (fun z => ¬ S.QS (swapFun (fun z => ¬ S.QS F ck emu z) F H) ck emu z) =
      fun z => ¬ S.QS F ck emu z := by
  have hoff : ∀ z, S.QS F ck emu z → swapFun (fun z => ¬ S.QS F ck emu z) F H z = F z :=
    fun z hz => by unfold swapFun; rw [if_neg (not_not.2 hz)]
  obtain ⟨hk, hQ⟩ := S.QS_stable hoff
  exact ⟨hk, funext fun z => propext (not_congr (hQ z))⟩

lemma psiS_psiS {m Bq : ℕ} (x : S.OmS m Bq) : S.psiS (S.psiS x) = x := by
  obtain ⟨⟨F, ck, cp, emu, pad⟩, H, cqs⟩ := x
  have h := (S.psiS_QS F H ck emu).2
  simp only [psiS, h, swapFun_swapFun]

noncomputable def psiSEquiv (m Bq : ℕ) : S.OmS m Bq ≃ S.OmS m Bq where
  toFun := S.psiS
  invFun := S.psiS
  left_inv := S.psiS_psiS
  right_inv := S.psiS_psiS

/-- The preprocessed database (before the pad) at resampled coins. -/
noncomputable def Xp (db : Fin N → Bool) {m Bq : ℕ} (x : S.OmS m Bq) : Fin M → Bool :=
  (S.prep (S.kOf (S.psiS x).1.1 x.1.2.1) db x.1.2.2.1).run (S.psiS x).1.1

/-- Shift the pad by the preprocessed database. -/
noncomputable def phiS (db : Fin N → Bool) {m Bq : ℕ} (x : S.OmS m Bq) : S.OmS m Bq :=
  ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, fun y => xor (x.1.2.2.2.2 y) (S.Xp db x y)), x.2)

lemma phiS_phiS (db : Fin N → Bool) {m Bq : ℕ} (x : S.OmS m Bq) :
    S.phiS db (S.phiS db x) = x := by
  obtain ⟨⟨F, ck, cp, emu, pad⟩, H, cqs⟩ := x
  simp only [phiS, Xp, psiS, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

noncomputable def phiSEquiv (db : Fin N → Bool) (m Bq : ℕ) : S.OmS m Bq ≃ S.OmS m Bq where
  toFun := S.phiS db
  invFun := S.phiS db
  left_inv := S.phiS_phiS db
  right_inv := S.phiS_phiS db

lemma view_psi_phi {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) {m Bq : ℕ} (db : Fin N → Bool)
    (u : Fin Bq → Fin N) (x : S.OmS m Bq) :
    (S.splitT tK tQ m).view db u (S.psiS (S.phiS db x)) =
      (x.1.2.2.2.2, S.Yf x.1.1 x.1.2.1 u x.2.2) := by
  obtain ⟨⟨F, ck, cp, emu, pad⟩, H, cqs⟩ := x
  obtain ⟨hk, hP⟩ := S.psiS_QS F H ck emu
  have hRt : ∀ pad' : Fin M → Bool, S.Rtil (S.tkeygen tK tQ m
      (swapFun (fun z => ¬ S.QS F ck emu z) F H, ck, cp, emu, pad')).2
      (swapFun (fun z => ¬ S.QS F ck emu z) H F) = F := by
    intro pad'
    funext z
    rw [S.Rtil_tkeygen hq]
    simp only
    have hQ : S.QS (swapFun (fun z => ¬ S.QS F ck emu z) F H) ck emu z ↔ S.QS F ck emu z := by
      have := congrFun hP z
      simp only [eq_iff_iff, not_iff_not] at this
      exact this
    rw [if_congr hQ rfl rfl]
    split_ifs with h
    · unfold swapFun; rw [if_neg (not_not.2 h)]
    · unfold swapFun; rw [if_pos h]
  have t2 : ∀ c : S.TCK m, (S.tkeygen tK tQ m c).2.1 = S.kOf c.1 c.2.1 := fun _ => rfl
  have t1 : ∀ c : S.TCK m, (S.tkeygen tK tQ m c).1 = c := fun _ => rfl
  simp only [SplitScheme.view, splitT, phiS, psiS, t1, t2, hRt, hk, Xp]
  refine Prod.ext ?_ rfl
  funext y
  simp only
  cases (OA.run (swapFun (fun z => ¬S.QS F ck emu z) F H) (S.prep (S.kOf F ck) db cp) y) <;>
    simp


/-- Security of the split scheme. -/
theorem splitT_secure {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) (m Bq : ℕ) {δ : ℝ}
    (hs : S.Secure (srfOracle D) Bq δ) : (S.splitT tK tQ m).SKSecure Bq δ := by
  intro db u v hcond
  have hδ := hs db u v hcond
  have hsd0 := sd_nonneg (S.view (srfOracle D) db u) (S.view (srfOracle D) db v)
  rcases isEmpty_or_nonempty (S.OmS m Bq) with hE | hE
  · have : sd ((S.splitT tK tQ m).view db u) ((S.splitT tK tQ m).view db v) = 0 := by
      unfold sd pmass prob
      have : Fintype.card ((S.splitT tK tQ m).CK × (S.splitT tK tQ m).Kr ×
          (Fin Bq → (S.splitT tK tQ m).CQ)) = 0 := Fintype.card_eq_zero_iff.2 hE
      simp [this]
    linarith
  obtain ⟨⟨F0, ck0, cp0, emu0, pad0⟩, H0, cqs0⟩ := hE
  have : Nonempty S.CP := ⟨cp0⟩
  have : Nonempty (Fin N → Fin m → S.CQ) := ⟨emu0⟩
  -- Step A: pull back along the resampling and pad shift
  set W : (Fin Bq → Fin N) → S.OmS m Bq → (Fin M → Bool) × (Fin Bq → Fin ℓ → Fin M) :=
    fun w x => (x.1.2.2.2.2, S.Yf x.1.1 x.1.2.1 w x.2.2) with hW
  have hA : ∀ w : Fin Bq → Fin N,
      (S.splitT tK tQ m).view db w ∘ ((S.phiSEquiv db m Bq).trans (S.psiSEquiv m Bq)) =
        W w := by
    intro w; funext x
    exact S.view_psi_phi hq db w x
  have stepA : sd ((S.splitT tK tQ m).view db u) ((S.splitT tK tQ m).view db v) =
      sd (W u) (W v) := by
    rw [← hA u, ← hA v]
    exact (sd_equiv (Ω₁ := (S.splitT tK tQ m).CK × (S.splitT tK tQ m).Kr ×
        (Fin Bq → (S.splitT tK tQ m).CQ))
      (Ω₂ := (S.splitT tK tQ m).CK × (S.splitT tK tQ m).Kr × (Fin Bq → (S.splitT tK tQ m).CQ))
      ((S.phiSEquiv db m Bq).trans (S.psiSEquiv m Bq))
      ((S.phiSEquiv db m Bq).trans (S.psiSEquiv m Bq))
      ((S.splitT tK tQ m).view db u) ((S.splitT tK tQ m).view db v)).symm
  -- Step B: the pad coordinate is uniform and independent
  set Yp : (Fin Bq → Fin N) → (D → Bool) × S.CK × (Fin Bq → S.CQ) → (Fin Bq → Fin ℓ → Fin M) :=
    fun w r => S.Yf r.1 r.2.1 w r.2.2 with hYp
  let e3 : S.OmS m Bq ≃ (Fin M → Bool) ×
      (((D → Bool) × S.CK × (Fin Bq → S.CQ)) × (S.CP × (Fin N → Fin m → S.CQ) × (D → Bool))) :=
    { toFun := fun x => (x.1.2.2.2.2, ((x.1.1, x.1.2.1, x.2.2), (x.1.2.2.1, x.1.2.2.2.1, x.2.1)))
      invFun := fun z => ((z.2.1.1, z.2.1.2.1, z.2.2.1, z.2.2.2.1, z.1), z.2.2.2.2, z.2.1.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hWp : ∀ w a y, pmass (W w) (a, y) =
      1 / Fintype.card (Fin M → Bool) * pmass (Yp w) y := by
    intro w a y
    rw [← pmass_equiv e3.symm]
    have := pmass_indep (fun p : Fin M → Bool => p)
      (fun r : ((D → Bool) × S.CK × (Fin Bq → S.CQ)) ×
        (S.CP × (Fin N → Fin m → S.CQ) × (D → Bool)) => Yp w r.1) a y
    rw [pmass_id, pmass_fst (Yp w)] at this
    exact this
  have stepB : sd (W u) (W v) = sd (Yp u) (Yp v) := by
    unfold sd
    rw [Fintype.sum_prod_type]
    simp only [hWp, ← mul_sub, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 / Fintype.card (Fin M → Bool)), ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (Fin M → Bool) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp
  -- Step C: the same law as the positions in the SRF scheme
  have hY : ∀ w y, pmass (fun c => (S.view (srfOracle D) db w c).2) y = pmass (Yp w) y := by
    intro w y
    let e4 : (D → Bool) × S.CK × S.CP × (Fin Bq → S.CQ) ≃
        ((D → Bool) × S.CK × (Fin Bq → S.CQ)) × S.CP :=
      { toFun := fun c => ((c.1, c.2.1, c.2.2.2), c.2.2.1)
        invFun := fun z => (z.1.1, z.1.2.1, z.2, z.1.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← pmass_equiv e4.symm]
    exact pmass_fst (Yp w) y
  have stepC : sd (Yp u) (Yp v) = sd (fun c => (S.view (srfOracle D) db u c).2)
      (fun c => (S.view (srfOracle D) db v c).2) :=
    (sd_congr_pmass _ _ _ _ (fun y => (hY u y).symm) (fun y => (hY v y).symm))
  have stepD := sd_comp_le (S.view (srfOracle D) db u) (S.view (srfOracle D) db v) Prod.snd
  rw [stepA, stepB, stepC]
  exact stepD.trans hδ

end OScheme

end CityLMW25

namespace CityLMW25

theorem split_of_srf' {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ D Bool) {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) (m : ℕ) :
    ∃ T : SplitScheme N M ℓ,
      (∀ ε : ℝ, S.Correct (srfOracle D) ε →
        T.Correct (ε + 2 * (tQ : ℝ) * tP / (m + 1))) ∧
      (∀ (Bq : ℕ) (δ : ℝ), S.Secure (srfOracle D) Bq δ → T.SKSecure Bq δ) ∧
      Fintype.card T.Kq ≤ Fintype.card S.K * (2 * Fintype.card D + 1) ^ (tK + N * m * tQ) :=
  ⟨S.splitT tK tQ m, fun _ hc => S.splitT_correct hq m hc,
    fun Bq _ hs => S.splitT_secure hq m Bq hs, le_of_eq (S.card_splitT_Kq tK tQ m)⟩

end CityLMW25

open CityLMW25 in
theorem solution {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ D Bool) {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) (m : ℕ) :
    ∃ T : SplitScheme N M ℓ,
      (∀ ε : ℝ, S.Correct (srfOracle D) ε →
        T.Correct (ε + 2 * (tQ : ℝ) * tP / (m + 1))) ∧
      (∀ (Bq : ℕ) (δ : ℝ), S.Secure (srfOracle D) Bq δ → T.SKSecure Bq δ) ∧
      Fintype.card T.Kq ≤ Fintype.card S.K * (2 * Fintype.card D + 1) ^ (tK + N * m * tQ) := by
  apply CityLMW25.split_of_srf' <;> assumption
