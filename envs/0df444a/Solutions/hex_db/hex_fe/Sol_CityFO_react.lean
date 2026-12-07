-- Prove2me | solution 1 for CityFO.react
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:23.839756+00:00
-- url     : https://prove2.me/submissions/b5951741-6723-4783-be44-cd47e7b2ee20

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

-- ===== Prob =====

namespace CityFO

open Classical

/-- Real indicator. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_of {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_sub_le (p q : Prop) : ind p - ind q ≤ ind (p ∧ ¬ q) := by
  unfold ind; split_ifs <;> simp_all
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ ω, ind (E ω)) / Fintype.card Ω := by
  unfold prob ind
  congr 1
  rw [Finset.sum_boole]

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  rw [prob_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  rw [prob_eq_sum]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    calc (∑ ω, ind (E ω)) ≤ ∑ _ω : Ω, (1 : ℝ) := Finset.sum_le_sum fun _ _ => ind_le_one _
      _ = Fintype.card Ω := by simp

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  rw [prob_eq_sum, prob_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_mono (h ω))
    (Nat.cast_nonneg _)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun ω => E ω ∨ F ω) ≤ prob E + prob F := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_or_le _ _)
    (Nat.cast_nonneg _)

lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob E - prob F ≤ prob (fun ω => E ω ∧ ¬ F ω) := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← sub_div, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_sub_le _ _)
    (Nat.cast_nonneg _)

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω' → Prop) :
    prob (fun ω => F (e ω)) = prob F := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω' => ind (F ω'))

lemma prob_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Prop) :
    prob (fun _ : Ω => p) = ind p := by
  rw [prob_eq_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Probability over a product as the average of the fibre probabilities. -/
lemma prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / Fintype.card α := by
  simp only [prob_eq_sum, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm]

/-- Average of values bounded by `c` is bounded by `c`. -/
lemma avg_le {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ a, f a ≤ c) :
    (∑ a, f a) / Fintype.card α ≤ c := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · simp [h0, hc]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc (∑ a, f a) ≤ ∑ _a : α, c := Finset.sum_le_sum fun a _ => h a
      _ = c * Fintype.card α := by simp [mul_comm]

lemma prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ a, prob (fun b => E (a, b)) ≤ c) : prob E ≤ c := by
  rw [prob_prod]; exact avg_le _ c hc h

/-- Splitting a uniform function at one coordinate. -/
lemma sum_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (g : (I → R) → ℝ) (hg : ∀ f w, g (Function.update f i w) = g f) (v : R) :
    ∑ f : I → R, ind (f i = v) * g f = (∑ f : I → R, g f) / Fintype.card R := by
  have key : ∀ v', ∑ f : I → R, ind (f i = v') * g f = ∑ f : I → R, ind (f i = v) * g f := by
    intro v'
    let φ : (I → R) ≃ (I → R) :=
      { toFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        invFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        left_inv := fun f => by simp
        right_inv := fun f => by simp }
    rw [← Equiv.sum_comp φ]
    apply Finset.sum_congr rfl
    intro f _
    simp only [φ, Equiv.coe_fn_mk, Function.update_self, hg]
    congr 1
    apply ind_congr
    constructor
    · intro h
      have := congrArg (Equiv.swap v v') h
      simpa using this
    · intro h; rw [h]; simp
  have hsum : ∑ f : I → R, g f = ∑ v' : R, ∑ f : I → R, ind (f i = v') * g f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul]
    have : ∑ v' : R, ind (f i = v') = 1 := by
      unfold ind
      rw [Finset.sum_ite_eq]; simp
    rw [this, one_mul]
  rw [hsum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card R : ℝ) ≠ 0 := by
    haveI : Nonempty R := ⟨v⟩
    exact_mod_cast (Fintype.card_ne_zero (α := R))
  field_simp

lemma prob_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (G : (I → R) → R → Prop) (hG : ∀ f w v, G (Function.update f i w) v ↔ G f v) :
    prob (fun f => G f (f i)) = (∑ v, prob (fun f => G f v)) / Fintype.card R := by
  simp only [prob_eq_sum]
  have h1 : ∀ f : I → R, ind (G f (f i)) = ∑ v : R, ind (f i = v) * ind (G f v) := by
    intro f
    rw [Finset.sum_eq_single (f i)]
    · simp [ind_of]
    · intro b _ hb; rw [ind_of_not (Ne.symm hb), zero_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [fun v => sum_split i (fun f => ind (G f v)) (fun f w => ind_congr (hG f w v)) v]
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl; intro v _
  ring

lemma prob_marg_right {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (E : β → Prop) :
    prob (fun x : α × β => E x.2) = prob E := by
  rw [prob_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma prob_le_of_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) (f : Ω → ℝ)
    (h : ∀ ω, ind (E ω) ≤ f ω) : prob E ≤ (∑ ω, f ω) / Fintype.card Ω := by
  rw [prob_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma prob_empty_type {Ω : Type*} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  simp [prob]

lemma abs_prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop)
    (h : ∀ ω, ¬ B ω → (E ω ↔ F ω)) : |prob E - prob F| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le F E
    have h2 : prob (fun ω => F ω ∧ ¬ E ω) ≤ prob B := prob_mono fun ω hω => by
      by_contra hb; exact hω.2 ((h ω hb).2 hω.1)
    linarith
  · have := prob_sub_le E F
    have h2 : prob (fun ω => E ω ∧ ¬ F ω) ≤ prob B := prob_mono fun ω hω => by
      by_contra hb; exact hω.2 ((h ω hb).1 hω.1)
    linarith

end CityFO

-- ===== OC =====

namespace CityFO

open Classical

namespace OComp
variable {Q R α β : Type}

@[simp] lemma eval_ret (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).eval O = a := rfl
@[simp] lemma eval_query (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).eval O = (k (O q)).eval O := rfl
@[simp] lemma queries_ret (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).queries O = [] := rfl
@[simp] lemma queries_query (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).queries O = q :: (k (O q)).queries O := rfl
@[simp] lemma bind_ret' (a : α) (f : α → OComp Q R β) : (OComp.ret a).bind f = f a := rfl
@[simp] lemma bind_query (q : Q) (k : R → OComp Q R α) (f : α → OComp Q R β) :
    (OComp.query q k).bind f = .query q (fun r => (k r).bind f) := rfl

lemma eval_bind (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).eval O = (f (c.eval O)).eval O := by
  induction c with
  | ret a => rfl
  | query q k ih => exact ih (O q)

lemma queries_bind (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).queries O = c.queries O ++ (f (c.eval O)).queries O := by
  induction c with
  | ret a => rfl
  | query q k ih => simp [ih]

/-- Simulation against a function oracle is a stateful run. -/
lemma eval_sim {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) (O : Q' → R')
    (c : OComp Q R α) (s : S) :
    (OComp.sim h c s).eval O = c.run (fun s q => (h s q).eval O) s := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih =>
    simp only [OComp.sim, OComp.run]
    rw [eval_bind]
    exact ih _ _

/-- Runs against a stateless oracle with a state that is threaded but ignored. -/
lemma run_fst_eq_eval {S : Type} (O : Q → R) (u : S → Q → S) (c : OComp Q R α) (s : S) :
    (c.run (fun s q => (O q, u s q)) s).1 = c.eval O := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih => exact ih _ _

lemma eval_congr_noBad (O₁ O₂ : Q → R) (bad : Q → Prop) (h : ∀ q, ¬ bad q → O₁ q = O₂ q)
    (c : OComp Q R α) (hc : ∀ q ∈ c.queries O₁, ¬ bad q) :
    c.eval O₁ = c.eval O₂ ∧ c.queries O₁ = c.queries O₂ := by
  induction c with
  | ret a => simp
  | query q k ih =>
    simp only [queries_query, List.mem_cons, forall_eq_or_imp] at hc
    have hq := h q hc.1
    simp only [eval_query, queries_query, hq]
    rw [hq] at hc
    obtain ⟨h1, h2⟩ := ih (O₂ q) hc.2
    exact ⟨h1, by rw [h2]⟩

lemma bounded_mono {p : Q → Bool} (c : OComp Q R α) {n m : ℕ} (h : c.Bounded p n)
    (hnm : n ≤ m) : c.Bounded p m := by
  induction c generalizing n m with
  | ret a => trivial
  | query q k ih =>
    simp only [OComp.Bounded] at h ⊢
    split_ifs at h ⊢ with hq
    · exact ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩
    · exact fun r => ih r (h r) hnm

lemma bounded_bind {p : Q → Bool} (c : OComp Q R α) (f : α → OComp Q R β) {a b : ℕ}
    (hc : c.Bounded p a) (hf : ∀ x, (f x).Bounded p b) : (c.bind f).Bounded p (a + b) := by
  induction c generalizing a with
  | ret x => exact bounded_mono _ (hf x) (by omega)
  | query q k ih =>
    simp only [bind_query, OComp.Bounded] at hc ⊢
    split_ifs at hc ⊢ with hq
    · refine ⟨by omega, fun r => ?_⟩
      have := ih r (hc.2 r)
      rwa [show a - 1 + b = a + b - 1 by omega] at this
    · exact fun r => ih r (hc r)

lemma bounded_ret {p : Q → Bool} (a : α) (n : ℕ) : (OComp.ret a : OComp Q R α).Bounded p n :=
  trivial

/-- Query budget of a simulation, with two weighted inner predicates. -/
lemma bounded_sim {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) (p : Q' → Bool)
    (p1 p2 : Q → Bool) (a b : ℕ)
    (hh : ∀ s q, (h s q).Bounded p ((if p1 q then a else 0) + (if p2 q then b else 0)))
    (c : OComp Q R α) (n1 n2 : ℕ) (hc1 : c.Bounded p1 n1) (hc2 : c.Bounded p2 n2) (s : S) :
    (OComp.sim h c s).Bounded p (a * n1 + b * n2) := by
  induction c generalizing n1 n2 s with
  | ret x => trivial
  | query q k ih =>
    simp only [OComp.sim]
    simp only [OComp.Bounded] at hc1 hc2
    have key : ∀ m1 m2 : ℕ, (∀ r, (k r).Bounded p1 m1) → (∀ r, (k r).Bounded p2 m2) →
        (if p1 q then a else 0) + (if p2 q then b else 0) + (a * m1 + b * m2) ≤ a * n1 + b * n2 →
        ((h s q).bind fun rs => OComp.sim h (k rs.1) rs.2).Bounded p (a * n1 + b * n2) := by
      intro m1 m2 h1 h2 hle
      exact bounded_mono _ (bounded_bind _ _ (hh s q) (fun rs => ih rs.1 m1 m2 (h1 _) (h2 _) _)) hle
    split_ifs at hc1 hc2 with e1 e2 e2
    · exact key (n1 - 1) (n2 - 1) hc1.2 hc2.2 (by simp [e1, e2]; nlinarith [hc1.1, hc2.1, Nat.sub_add_cancel hc1.1, Nat.sub_add_cancel hc2.1])
    · exact key (n1 - 1) n2 hc1.2 hc2 (by simp [e1, e2]; nlinarith [hc1.1, Nat.sub_add_cancel hc1.1])
    · exact key n1 (n2 - 1) hc1 hc2.2 (by simp [e1, e2]; nlinarith [hc2.1, Nat.sub_add_cancel hc2.1])
    · exact key n1 n2 hc1 hc2 (by simp [e1, e2])

/-- Bounded ⇒ at most `n` matching queries on the path. -/
lemma countP_queries_le {p : Q → Bool} (O : Q → R) (c : OComp Q R α) {n : ℕ}
    (hc : c.Bounded p n) : (c.queries O).countP p ≤ n := by
  induction c generalizing n with
  | ret a => simp
  | query q k ih =>
    simp only [OComp.Bounded] at hc
    simp only [queries_query, List.countP_cons]
    by_cases hq : p q = true
    · rw [if_pos hq] at hc
      have := ih (O q) (hc.2 (O q)); simp [hq]; omega
    · rw [if_neg hq] at hc
      have := ih (O q) (hc (O q)); simp [hq]; omega

end OComp

end CityFO

-- ===== TCorrect =====

namespace CityFO

open Classical

lemma T_dec_enc {KC RC PK SK M CT : Type} [DecidableEq CT] (E : PKE KC RC PK SK M CT)
    (G : M → RC) (kc : KC) (m : M) (u : Unit) :
    (T E G).dec ((T E G).keygen kc).2 ((T E G).enc ((T E G).keygen kc).1 m u) = some m ↔
      E.dec (E.keygen kc).2 (E.enc (E.keygen kc).1 m (G m)) = some m := by
  simp only [T]
  rcases h : E.dec (E.keygen kc).2 (E.enc (E.keygen kc).1 m (G m)) with _ | m'
  · simp
  · simp only [Option.bind_some, Option.some.injEq]
    by_cases hm : m' = m
    · subst hm; simp
    · split_ifs <;> simp [hm]

/-- Pr over a uniform function of an event of its value at one point. -/
lemma prob_eval_pt {M RC : Type} [Fintype M] [DecidableEq M] [Fintype RC] [Nonempty RC] (m : M)
    (P : RC → Prop) :
    prob (fun G : M → RC => P (G m)) = prob P := by
  rw [prob_split (I := M) (R := RC) m (fun _ v => P v) (fun _ _ _ => Iff.rfl)]
  simp only [prob_const]
  rw [prob_eq_sum]

lemma prob_fail_eq {KC RC PK SK M CT : Type} [Fintype RC] [DecidableEq M]
    (E : PKE KC RC PK SK M CT) (kc : KC) (m : M) :
    prob (fun r : RC => E.dec (E.keygen kc).2 (E.enc (E.keygen kc).1 m r) ≠ some m) =
      (failCnt E kc m : ℝ) / Fintype.card RC := by
  unfold prob failCnt; congr 2; congr 1; ext r; simp

lemma corrErr_nonneg {KC RC PK SK M CT : Type} [Fintype KC] [Fintype RC] [Fintype M]
    [DecidableEq M] (E : PKE KC RC PK SK M CT) : 0 ≤ corrErr E := by
  unfold corrErr; positivity

theorem T_correct' {KC RC PK SK M CT : Type} [Fintype KC] [Fintype RC] [Fintype M]
    [DecidableEq M] [DecidableEq CT] (E : PKE KC RC PK SK M CT) :
    failAvg (TF E) ≤ corrErr E := by
  unfold failAvg
  rcases isEmpty_or_nonempty RC with hRC | hRC
  · haveI : IsEmpty ((M → RC) × KC × M × Unit) :=
      ⟨fun w => hRC.false (w.1 w.2.2.1)⟩
    rw [prob_empty_type]; exact corrErr_nonneg E
  have hiff : ∀ w : (M → RC) × KC × M × Unit,
      ((TF E w.1).dec ((TF E w.1).keygen w.2.1).2
        ((TF E w.1).enc ((TF E w.1).keygen w.2.1).1 w.2.2.1 w.2.2.2) ≠ some w.2.2.1) ↔
      E.dec (E.keygen w.2.1).2 (E.enc (E.keygen w.2.1).1 w.2.2.1 (w.1 w.2.2.1)) ≠ some w.2.2.1 := by
    intro w; rw [Ne, Ne, T_dec_enc]
  rw [prob_congr hiff]
  let e : ((KC × M × Unit) × (M → RC)) ≃ (M → RC) × KC × M × Unit := Equiv.prodComm _ _
  rw [← prob_equiv e, prob_prod]
  simp only [e, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  have hfib : ∀ a : KC × M × Unit,
      prob (fun G : M → RC => E.dec (E.keygen a.1).2 (E.enc (E.keygen a.1).1 a.2.1 (G a.2.1)) ≠
        some a.2.1) = (failCnt E a.1 a.2.1 : ℝ) / Fintype.card RC := by
    intro a
    rw [prob_eval_pt a.2.1 (fun r => E.dec (E.keygen a.1).2 (E.enc (E.keygen a.1).1 a.2.1 r) ≠
      some a.2.1), prob_fail_eq]
  simp only [hfib]
  unfold corrErr
  rcases Nat.eq_zero_or_pos (Fintype.card M) with hM | hM
  · haveI : IsEmpty M := Fintype.card_eq_zero_iff.mp hM
    have : Fintype.card (KC × M × Unit) = 0 := by simp [hM]
    rw [this]; simp
  have hRCpos : (0 : ℝ) < Fintype.card RC := by exact_mod_cast Fintype.card_pos
  have hb : ∀ a : KC × M × Unit, (failCnt E a.1 a.2.1 : ℝ) / Fintype.card RC ≤
      ((Finset.univ.sup (failCnt E a.1) : ℕ) : ℝ) / Fintype.card RC := by
    intro a
    apply div_le_div_of_nonneg_right _ hRCpos.le
    exact_mod_cast Finset.le_sup (f := failCnt E a.1) (Finset.mem_univ a.2.1)
  calc (∑ a : KC × M × Unit, (failCnt E a.1 a.2.1 : ℝ) / Fintype.card RC) /
        Fintype.card (KC × M × Unit)
      ≤ (∑ a : KC × M × Unit, ((Finset.univ.sup (failCnt E a.1) : ℕ) : ℝ) / Fintype.card RC) /
        Fintype.card (KC × M × Unit) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hb a) (Nat.cast_nonneg _)
    _ = ((∑ kc : KC, Finset.univ.sup (failCnt E kc) : ℕ) : ℝ) /
        ((Fintype.card KC : ℝ) * (Fintype.card RC : ℝ)) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_unit, Nat.cast_mul, Nat.cast_one, mul_one]
      push_cast
      have hMr : (0 : ℝ) < Fintype.card M := by exact_mod_cast hM
      rcases Nat.eq_zero_or_pos (Fintype.card KC) with hK | hK
      · simp [hK]
      have hKr : (0 : ℝ) < Fintype.card KC := by exact_mod_cast hK
      simp_rw [mul_div_assoc', ← Finset.sum_div, ← Finset.mul_sum]
      field_simp

end CityFO

-- ===== TA =====

namespace CityFO

open Classical

/-- A bad step occurs on the path of `c` run against the stateful oracle `O`. -/
def BadRun {Q R S α : Type} (O : S → Q → R × S) (bad : S → Q → Prop) :
    OComp Q R α → S → Prop
  | .ret _, _ => False
  | .query q k, s => bad s q ∨ BadRun O bad (k (O s q).1) (O s q).2

lemma run_congr {Q R S α : Type} (O₁ O₂ : S → Q → R × S) (bad : S → Q → Prop)
    (Inv : S → Prop)
    (h : ∀ s q, Inv s → ¬ bad s q → O₁ s q = O₂ s q ∧ Inv (O₁ s q).2)
    (c : OComp Q R α) (s : S) (hs : Inv s) (hb : ¬ BadRun O₁ bad c s) :
    c.run O₁ s = c.run O₂ s := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih =>
    simp only [BadRun, not_or] at hb
    obtain ⟨h1, h2⟩ := h s q hs hb.1
    simp only [OComp.run]
    rw [← h1]
    exact ih _ _ h2 hb.2

/-- Splitting an event on the value of a function. -/
lemma prob_sum_cases {Ω R : Type} [Fintype Ω] [Fintype R] (f : Ω → R) (P : Ω → R → Prop) :
    prob (fun ω => P ω (f ω)) = ∑ r, prob (fun ω => f ω = r ∧ P ω r) := by
  simp only [prob_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (f ω)]
  · apply ind_congr; simp
  · intro r _ hr; apply ind_of_not; intro h; exact hr h.1.symm
  · simp

lemma prob_sum_cases' {Ω R : Type} [Fintype Ω] [Fintype R] (f : Ω → R) (A : Ω → Prop) :
    prob A = ∑ r, prob (fun ω => A ω ∧ f ω = r) := by
  have := prob_sum_cases f (fun ω _ => A ω)
  rw [this]; apply Finset.sum_congr rfl; intro r _; apply prob_congr; intro ω; exact and_comm

/-- Independence of a uniform function's value at a point from events not reading it. -/
lemma prob_indep {M RC : Type} [Fintype M] [DecidableEq M] [Fintype RC] [Nonempty RC]
    (x : M) (A : (M → RC) → Prop) (hA : ∀ G y, A (Function.update G x y) ↔ A G)
    (P : RC → Prop) :
    prob (fun G => A G ∧ P (G x)) = prob A * prob P := by
  rw [prob_split (I := M) (R := RC) x (fun G v => A G ∧ P v)
    (fun G w v => by simp only [hA])]
  have : ∀ v, prob (fun G : M → RC => A G ∧ P v) = prob A * ind (P v) := by
    intro v
    by_cases hv : P v
    · rw [ind_of hv, mul_one]; apply prob_congr; intro G; simp [hv]
    · rw [ind_of_not hv, mul_zero]
      have : (fun G : M → RC => A G ∧ P v) = fun _ => False := by funext G; simp [hv]
      rw [this]; simp [prob]
  simp only [this]
  rw [← Finset.mul_sum, mul_div_assoc, prob_eq_sum P]

end CityFO

-- ===== RA =====

namespace CityFO

open Classical

lemma prob_margL {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun x : α × β => E x.1) = prob E := by
  rw [← prob_equiv (Equiv.prodComm β α)]
  simp only [Equiv.prodComm_apply, Prod.fst_swap]
  exact prob_marg_right E

/-- Relational simulation of stateful runs. -/
lemma run_rel {Q R S₁ S₂ α : Type} (O₁ : S₁ → Q → R × S₁) (O₂ : S₂ → Q → R × S₂)
    (Rel : S₁ → S₂ → Prop)
    (h : ∀ s t q, Rel s t → (O₁ s q).1 = (O₂ t q).1 ∧ Rel (O₁ s q).2 (O₂ t q).2)
    (c : OComp Q R α) (s : S₁) (t : S₂) (hst : Rel s t) :
    (c.run O₁ s).1 = (c.run O₂ t).1 ∧ Rel (c.run O₁ s).2 (c.run O₂ t).2 := by
  induction c generalizing s t with
  | ret a => exact ⟨rfl, hst⟩
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h s t q hst
    simp only [OComp.run]
    rw [← h1]
    exact ih _ _ _ h2

/-- Abstract lazy-sampling union bound for an eagerly sampled function `h`. -/
theorem lazy_gen {Z T S Q R α : Type} [Fintype Z] [DecidableEq Z] [Fintype T] [Nonempty T]
    [Fintype R] (O : (Z → T) → S → Q → R × S) (nxt : S → Q → S)
    (hnxt : ∀ h s q, (O h s q).2 = nxt s q)
    (known : S → Z → Prop) (hmono : ∀ s q z, known s z → known (nxt s q) z)
    (hans : ∀ h s q x y, ¬ known (nxt s q) x → (O (Function.update h x y) s q).1 = (O h s q).1)
    (bad : (Z → T) → S → Q → Prop) (p : Q → Bool) (ε : ℝ) (hε : 0 ≤ ε)
    (hbad : ∀ s q (Aev : (Z → T) → Prop),
      (∀ h x y, ¬ known s x → (Aev (Function.update h x y) ↔ Aev h)) →
      prob (fun h => Aev h ∧ bad h s q) ≤ (if p q then ε else 0) * prob Aev)
    (c : OComp Q R α) :
    ∀ (s : S) (n : ℕ) (Aev : (Z → T) → Prop), c.Bounded p n →
      (∀ h x y, ¬ known s x → (Aev (Function.update h x y) ↔ Aev h)) →
      prob (fun h => Aev h ∧ BadRun (O h) (bad h) c s) ≤ n * ε * prob Aev := by
  induction c with
  | ret a =>
    intro s n Aev _ _
    have : (fun h : Z → T => Aev h ∧ BadRun (O h) (bad h) (OComp.ret a) s) = fun _ => False := by
      funext h; simp [BadRun]
    have h0 : prob (fun _ : Z → T => False) = 0 := by simp [prob]
    rw [this, h0]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (prob_nonneg _)
  | query q k ih =>
    intro s n Aev hn hA
    simp only [BadRun, hnxt]
    have hstep : ∀ n' : ℕ, (∀ r, (k r).Bounded p n') →
        prob (fun h => Aev h ∧ BadRun (O h) (bad h) (k (O h s q).1) (nxt s q)) ≤
          n' * ε * prob Aev := by
      intro n' hk
      rw [prob_sum_cases (fun h => (O h s q).1)
        (fun h r => Aev h ∧ BadRun (O h) (bad h) (k r) (nxt s q))]
      rw [prob_sum_cases' (fun h => (O h s q).1) Aev, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      have := ih r (nxt s q) n' (fun h => Aev h ∧ (O h s q).1 = r) (hk r) (by
          intro h x y hx
          have hxs : ¬ known s x := fun h' => hx (hmono s q x h')
          rw [hA h x y hxs, hans h s q x y hx])
      refine le_trans (le_of_eq ?_) this
      apply prob_congr; intro h; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
      · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩
    have hsplit : prob (fun h => Aev h ∧ (bad h s q ∨
        BadRun (O h) (bad h) (k (O h s q).1) (nxt s q))) ≤
        prob (fun h => Aev h ∧ bad h s q) +
        prob (fun h => Aev h ∧ BadRun (O h) (bad h) (k (O h s q).1) (nxt s q)) := by
      refine le_trans (prob_mono ?_) (prob_or_le _ _)
      rintro h ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    refine le_trans hsplit ?_
    have hb := hbad s q Aev hA
    have hPA := prob_nonneg Aev
    simp only [OComp.Bounded] at hn
    by_cases hq : p q = true
    · rw [if_pos hq] at hn hb
      have h2 := hstep (n - 1) hn.2
      have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this] at h2
      nlinarith
    · rw [if_neg hq] at hn hb
      have h2 := hstep n hn
      nlinarith

/-- Resampling at a point chosen without reading a slice. -/
lemma prob_slice_point {Z T : Type} [Fintype Z] [DecidableEq Z] [Fintype T] [Nonempty T]
    (inS : Z → Prop) (pt : (Z → T) → Z) (hpt : ∀ h, inS (pt h))
    (hpinv : ∀ h x y, inS x → pt (Function.update h x y) = pt h)
    (Φ : (Z → T) → T → Prop) (hΦ : ∀ h x y v, inS x → (Φ (Function.update h x y) v ↔ Φ h v)) :
    prob (fun h => Φ h (h (pt h))) = prob (fun x : (Z → T) × T => Φ x.1 x.2) := by
  let φ : (Z → T) × T → (Z → T) × T := fun x => (Function.update x.1 (pt x.1) x.2, x.1 (pt x.1))
  have hφ : Function.Involutive φ := by
    intro x
    simp only [φ]
    rw [hpinv x.1 (pt x.1) x.2 (hpt x.1)]
    simp
  rw [← prob_equiv hφ.toPerm (fun x : (Z → T) × T => Φ x.1 x.2)]
  rw [← prob_margL (β := T) (fun h => Φ h (h (pt h)))]
  apply prob_congr
  intro x
  simp only [Function.Involutive.coe_toPerm, φ]
  rw [hΦ _ _ _ _ (hpt x.1)]
  try rw [hpinv x.1 (pt x.1) x.2 (hpt x.1)]
  try simp

end CityFO

-- ===== RB =====

namespace CityFO

open Classical

section RW
variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}

/-- World state: list of `H`-queried points, the challenge pair, the abort flag. -/
abbrev WS (Rs M C1 C2 : Type) := List (RHD Rs M C1 C2) × Option (M × M) × Bool

def pick (b : Bool) (mm : M × M) : M := if b then mm.2 else mm.1

def mkLog (E : PKE KC RC PK SK Rs C1) [DecidableEq Rs] (sk : SK) (h : RHD Rs M C1 C2 → Tg)
    (Lz : List (RHD Rs M C1 C2)) : List (RHD Rs M C1 C2 × Tg × Bool) :=
  Lz.map (fun z => (z, h z, decide (E.dec sk z.2.2.1 = some z.1)))

/-- The generic REACT world. -/
def wO [DecidableEq Rs] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]
    (Rst : Rs) (c1s : C1) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg)
    (chal : M × M → C2) (tagf : M × M → Tg)
    (decf : List (RHD Rs M C1 C2) → RCT C1 C2 Tg → Option M) :
    WS Rs M C1 C2 → RQ Rs M C1 C2 Tg → RR Ks M C1 C2 Tg × WS Rs M C1 C2
  | (Lz, pr, ab), .inl R => (.inl (g R), (Lz, pr, ab || decide (R = Rst)))
  | (Lz, pr, ab), .inr (.inl z) => (.inr (.inl (h z)), (Lz ++ [z], pr, ab || decide (z.1 = Rst)))
  | (Lz, none, ab), .inr (.inr (.inl mm)) =>
    (.inr (.inr (.inl (some (c1s, chal mm, tagf mm)))), (Lz, some mm, ab))
  | (Lz, some p, ab), .inr (.inr (.inl _)) => (.inr (.inr (.inl none)), (Lz, some p, ab))
  | (Lz, pr, ab), .inr (.inr (.inr c)) =>
    (.inr (.inr (.inr (if pr.map (fun mm => (c1s, chal mm, tagf mm)) = some c then none
      else decf Lz c))), (Lz, pr, ab))

/-- Next state (independent of the oracles). -/
def wNxt [DecidableEq Rs] (Rst : Rs) : WS Rs M C1 C2 → RQ Rs M C1 C2 Tg → WS Rs M C1 C2
  | (Lz, pr, ab), .inl R => (Lz, pr, ab || decide (R = Rst))
  | (Lz, pr, ab), .inr (.inl z) => (Lz ++ [z], pr, ab || decide (z.1 = Rst))
  | (Lz, none, ab), .inr (.inr (.inl mm)) => (Lz, some mm, ab)
  | (Lz, some p, ab), .inr (.inr (.inl _)) => (Lz, some p, ab)
  | (Lz, pr, ab), .inr (.inr (.inr _)) => (Lz, pr, ab)

lemma wO_snd [DecidableEq Rs] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]
    (Rst : Rs) (c1s : C1) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg)
    (chal : M × M → C2) (tagf : M × M → Tg)
    (decf : List (RHD Rs M C1 C2) → RCT C1 C2 Tg → Option M) (s : WS Rs M C1 C2)
    (q : RQ Rs M C1 C2 Tg) : (wO Rst c1s g h chal tagf decf s q).2 = wNxt Rst s q := by
  obtain ⟨Lz, pr, ab⟩ := s
  rcases q with R | z | mm | c
  · rfl
  · rfl
  · cases pr <;> rfl
  · rfl

/-- The static abort predicate: a `G`- or `H`-query at `R*`. -/
def isQ [DecidableEq Rs] (Rst : Rs) : RQ Rs M C1 C2 Tg → Prop
  | .inl R => R = Rst
  | .inr (.inl z) => z.1 = Rst
  | _ => False

lemma logDec_mk [DecidableEq Rs] [DecidableEq M] [DecidableEq C1] [DecidableEq C2]
    [DecidableEq Tg] (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (g : Rs → Ks) (sk : SK)
    (h : RHD Rs M C1 C2 → Tg) (Lz : List (RHD Rs M C1 C2)) (c : RCT C1 C2 Tg) (m : M) :
    logDec S g (mkLog E sk h Lz) c = some m ↔
      ∃ R, E.dec sk c.1 = some R ∧ S.dec (g R) c.2.1 = some m ∧
        (R, m, c.1, c.2.1) ∈ Lz ∧ h (R, m, c.1, c.2.1) = c.2.2 := by
  unfold logDec mkLog
  have key : ∀ e ∈ Lz.map (fun z => (z, h z, decide (E.dec sk z.2.2.1 = some z.1))),
      (e.2.2 && decide (e.1.2.2 = (c.1, c.2.1)) && decide (e.2.1 = c.2.2) &&
        decide (S.dec (g e.1.1) c.2.1 = some e.1.2.1)) = true →
      E.dec sk c.1 = some e.1.1 ∧ S.dec (g e.1.1) c.2.1 = some e.1.2.1 ∧
        (e.1.1, e.1.2.1, c.1, c.2.1) ∈ Lz ∧ h (e.1.1, e.1.2.1, c.1, c.2.1) = c.2.2 := by
    intro e he hp
    simp only [List.mem_map] at he
    obtain ⟨z, hz, rfl⟩ := he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    obtain ⟨R, m', c1, c2⟩ := z
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨h1, h4, hz, h3⟩
  constructor
  · intro hf
    rw [Option.map_eq_some_iff] at hf
    obtain ⟨e, he, rfl⟩ := hf
    have hmem := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    obtain ⟨h1, h2, h3, h4⟩ := key e hmem hp
    exact ⟨e.1.1, h1, h2, h3, h4⟩
  · rintro ⟨R, h1, h2, h3, h4⟩
    have hex : ∃ e ∈ Lz.map (fun z => (z, h z, decide (E.dec sk z.2.2.1 = some z.1))),
        (e.2.2 && decide (e.1.2.2 = (c.1, c.2.1)) && decide (e.2.1 = c.2.2) &&
          decide (S.dec (g e.1.1) c.2.1 = some e.1.2.1)) = true := by
      refine ⟨((R, m, c.1, c.2.1), h (R, m, c.1, c.2.1),
        decide (E.dec sk c.1 = some R)), List.mem_map.mpr ⟨_, h3, rfl⟩, ?_⟩
      simp [h1, h2, h4]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    rw [he]
    have hmem := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    obtain ⟨h1', h2', _, _⟩ := key e hmem hp
    rw [h1] at h1'
    cases h1'
    rw [h2] at h2'
    cases h2'
    rfl

lemma reactDec_some [DecidableEq Tg] (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (sk : SK) (c : RCT C1 C2 Tg) (m : M) :
    reactDec E S g h sk c = some m ↔
      ∃ R, E.dec sk c.1 = some R ∧ S.dec (g R) c.2.1 = some m ∧
        h (R, m, c.1, c.2.1) = c.2.2 := by
  unfold reactDec
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨R, h1, m', h2, h3⟩
    split_ifs at h3 with h4
    · cases h3; exact ⟨R, h1, h2, h4⟩
  · rintro ⟨R, h1, h2, h3⟩
    exact ⟨R, h1, m, h2, by simp [h3]⟩

end RW

end CityFO

-- ===== RC =====

namespace CityFO

open Classical

section RW
variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}

def knownW (Pst : M × M → RHD Rs M C1 C2) (s : WS Rs M C1 C2) (z : RHD Rs M C1 C2) : Prop :=
  z ∈ s.1 ∨ ∃ mm, s.2.1 = some mm ∧ z = Pst mm

def badD (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (g : Rs → Ks) (sk : SK)
    (Pst : M × M → RHD Rs M C1 C2) (h : RHD Rs M C1 C2 → Tg) (s : WS Rs M C1 C2) :
    RQ Rs M C1 C2 Tg → Prop
  | .inr (.inr (.inr c)) => ∃ R m, E.dec sk c.1 = some R ∧ S.dec (g R) c.2.1 = some m ∧
      ¬ knownW Pst s (R, m, c.1, c.2.1) ∧ h (R, m, c.1, c.2.1) = c.2.2
  | _ => False

lemma real_W_agree [DecidableEq Rs] [DecidableEq M] [DecidableEq C1] [DecidableEq C2]
    [DecidableEq Tg] (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (β : Bool) (s : WS Rs M C1 C2)
    (q : RQ Rs M C1 C2 Tg)
    (hb : ¬ badD E S g sk (fun mm => (Rst, pick β mm, c1s, S.enc (g Rst) (pick β mm))) h s q) :
    wO Rst c1s g h (fun mm => S.enc (g Rst) (pick β mm))
        (fun mm => h (Rst, pick β mm, c1s, S.enc (g Rst) (pick β mm)))
        (fun Lz c => logDec S g (mkLog E sk h Lz) c) s q =
      wO Rst c1s g h (fun mm => S.enc (g Rst) (pick β mm))
        (fun mm => h (Rst, pick β mm, c1s, S.enc (g Rst) (pick β mm)))
        (fun _ c => reactDec E S g h sk c) s q := by
  obtain ⟨Lz, pr, ab⟩ := s
  rcases q with R | z | mm | ⟨c1, c2, c3⟩
  · rfl
  · rfl
  · cases pr <;> rfl
  · simp only [wO, Prod.mk.injEq, and_true]
    congr 3
    split_ifs with hc
    · rfl
    apply Option.ext
    intro m
    rw [logDec_mk, reactDec_some]
    simp only [badD, knownW, not_exists, not_and, not_or] at hb
    constructor
    · rintro ⟨R, h1, h2, _, h4⟩; exact ⟨R, h1, h2, h4⟩
    · rintro ⟨R, h1, h2, h4⟩
      refine ⟨R, h1, h2, ?_, h4⟩
      by_contra hn
      apply hb R m h1 h2 ?_ h4
      refine ⟨hn, ?_⟩
      rintro mm' hpr hz
      apply hc
      simp only [Prod.mk.injEq] at hz
      obtain ⟨h5, h6, h7, h8⟩ := hz
      subst hpr
      simp only [Option.map_some, Option.some.injEq]
      simp only at h1 h2 h4 h7 h8
      subst h5 h6 h7 h8
      rw [← h4]

lemma prob_eq_zero_of {Ω : Type} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬ E ω) : prob E = 0 := by
  have : E = fun _ => False := by funext ω; simp [h ω]
  rw [this]; simp [prob]

lemma prob_eq_pt {T : Type} [Fintype T] [Nonempty T] (c3 : T) :
    prob (fun t : T => t = c3) = 1 / Fintype.card T := by
  unfold prob
  have hc : ∀ inst : DecidablePred (fun t : T => t = c3),
      (@Finset.filter _ (fun t => t = c3) inst Finset.univ).card = 1 := by
    intro inst; rw [Finset.card_eq_one]; exact ⟨c3, by ext; simp⟩
  rw [hc]; simp

lemma badD_bound [DecidableEq Rs] [DecidableEq M] [DecidableEq C1] [DecidableEq C2]
    [Fintype Rs] [Fintype M] [Fintype C1] [Fintype C2] [Fintype Tg] [Nonempty Tg]
    (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (g : Rs → Ks)
    (Pst : M × M → RHD Rs M C1 C2) (s : WS Rs M C1 C2) (q : RQ Rs M C1 C2 Tg)
    (Aev : (RHD Rs M C1 C2 → Tg) → Prop)
    (hA : ∀ h x y, ¬ knownW Pst s x → (Aev (Function.update h x y) ↔ Aev h)) :
    prob (fun h => Aev h ∧ badD E S g sk Pst h s q) ≤
      (if rIsD q then 1 / (Fintype.card Tg : ℝ) else 0) * prob Aev := by
  rcases q with R | z | mm | ⟨c1, c2, c3⟩
  · rw [prob_eq_zero_of (fun h hh => by simp [badD] at hh)]; simp [rIsD]
  · rw [prob_eq_zero_of (fun h hh => by simp [badD] at hh)]; simp [rIsD]
  · rw [prob_eq_zero_of (fun h hh => by simp [badD] at hh)]; simp [rIsD]
  simp only [rIsD, if_true]
  by_cases hex : ∃ R m, E.dec sk c1 = some R ∧ S.dec (g R) c2 = some m ∧
      ¬ knownW Pst s (R, m, c1, c2)
  · obtain ⟨R, m, h1, h2, h3⟩ := hex
    have hi := prob_indep (R, m, c1, c2) Aev (fun h y => hA h _ y h3) (fun t => t = c3)
    beta_reduce at hi
    apply le_trans (prob_mono (F := fun h => Aev h ∧ h (R, m, c1, c2) = c3) ?_)
    · rw [hi, prob_eq_pt, mul_comm]
    · rintro h ⟨hA', R', m', h1', h2', _, h4'⟩
      simp only at h1' h2' h4'
      rw [h1] at h1'; cases h1'
      rw [h2] at h2'; cases h2'
      exact ⟨hA', h4'⟩
  · rw [prob_eq_zero_of (fun h hh => by
      obtain ⟨_, R, m, h1, h2, h3, _⟩ := hh
      exact hex ⟨R, m, h1, h2, h3⟩)]
    exact mul_nonneg (by positivity) (prob_nonneg _)

theorem Bd_bound [DecidableEq Rs] [DecidableEq M] [DecidableEq C1] [DecidableEq C2]
    [DecidableEq Tg] [Fintype Rs] [Fintype M] [Fintype C1] [Fintype C2] [Fintype Tg]
    [Nonempty Tg] [Fintype Ks]
    (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1)
    (g : Rs → Ks) (β : Bool) (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (qD : ℕ)
    (hc : c.Bounded rIsD qD) :
    prob (fun h : RHD Rs M C1 C2 → Tg =>
      BadRun (wO Rst c1s g h (fun mm => S.enc (g Rst) (pick β mm))
        (fun mm => h (Rst, pick β mm, c1s, S.enc (g Rst) (pick β mm)))
        (fun Lz c => logDec S g (mkLog E sk h Lz) c))
        (badD E S g sk (fun mm => (Rst, pick β mm, c1s, S.enc (g Rst) (pick β mm))) h)
        c ([], none, false)) ≤ (qD : ℝ) / Fintype.card Tg := by
  set Pst : M × M → RHD Rs M C1 C2 := fun mm => (Rst, pick β mm, c1s, S.enc (g Rst) (pick β mm))
  have hTg : (0 : ℝ) < Fintype.card Tg := by exact_mod_cast Fintype.card_pos
  have h1 : prob (fun _ : RHD Rs M C1 C2 → Tg => True) = 1 := by
    rw [prob_const]; exact ind_of trivial
  have key := lazy_gen (Z := RHD Rs M C1 C2) (T := Tg)
    (fun h => wO Rst c1s g h (fun mm => S.enc (g Rst) (pick β mm))
        (fun mm => h (Pst mm)) (fun Lz c => logDec S g (mkLog E sk h Lz) c))
    (wNxt Rst) (fun h s q => wO_snd _ _ _ _ _ _ _ s q) (knownW Pst)
    (by
      rintro ⟨Lz, pr, ab⟩ q z hz
      rcases q with R | z' | mm | c
      · exact hz
      · rcases hz with hz | hz
        · exact Or.inl (by simp [wNxt, hz])
        · exact Or.inr hz
      · cases pr with
        | none =>
          rcases hz with hz | ⟨_, hz, _⟩
          · exact Or.inl hz
          · cases hz
        | some p => exact hz
      · exact hz)
    (by
      rintro h ⟨Lz, pr, ab⟩ q x y hx
      rcases q with R | z | mm | c
      · rfl
      · have : z ≠ x := by intro e; apply hx; left; simp [wNxt, e]
        simp [wO, Function.update_of_ne this]
      · cases pr with
        | none =>
          have : Pst mm ≠ x := by intro e; apply hx; right; exact ⟨mm, rfl, e.symm⟩
          simp [wO, Function.update_of_ne this]
        | some p => rfl
      · have hlog : mkLog E sk (Function.update h x y) Lz = mkLog E sk h Lz := by
          unfold mkLog
          apply List.map_congr_left
          intro z hz
          have : z ≠ x := by intro e; apply hx; left; rw [← e]; exact hz
          simp [Function.update_of_ne this]
        cases pr with
        | none => simp [wO, hlog]
        | some p =>
          have : Pst p ≠ x := by intro e; apply hx; right; exact ⟨p, rfl, e.symm⟩
          simp [wO, hlog, Function.update_of_ne this])
    (badD E S g sk Pst) rIsD (1 / Fintype.card Tg) (by positivity)
    (fun s q Aev hA => badD_bound E S sk g Pst s q Aev hA)
    c ([], none, false) qD (fun _ => True) hc (fun _ _ _ _ => Iff.rfl)
  simp only [true_and, h1, mul_one] at key
  calc _ ≤ (qD : ℝ) * (1 / Fintype.card Tg) := key
    _ = _ := by ring

end RW

end CityFO

-- ===== RD =====

namespace CityFO

open Classical

lemma BadRun_congr {Q R S α : Type} (O₁ O₂ : S → Q → R × S) (bad : Q → Prop)
    (Inv : S → Prop)
    (h : ∀ s q, Inv s → ¬ bad q → O₁ s q = O₂ s q ∧ Inv (O₁ s q).2)
    (c : OComp Q R α) (s : S) (hs : Inv s) :
    BadRun O₁ (fun _ q => bad q) c s ↔ BadRun O₂ (fun _ q => bad q) c s := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih =>
    simp only [BadRun]
    by_cases hq : bad q
    · simp [hq]
    · obtain ⟨h1, h2⟩ := h s q hs hq
      rw [← h1]
      simp only [hq, false_or]
      exact ih _ _ h2

section RW
variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}

lemma ab_mono [DecidableEq Rs] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]
    (Rst : Rs) (c1s : C1) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg)
    (chal : M × M → C2) (tagf : M × M → Tg)
    (decf : List (RHD Rs M C1 C2) → RCT C1 C2 Tg → Option M)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (s : WS Rs M C1 C2)
    (hs : s.2.2 = true) : (c.run (wO Rst c1s g h chal tagf decf) s).2.2.2 = true := by
  induction c generalizing s with
  | ret a => exact hs
  | query q k ih =>
    simp only [OComp.run]
    apply ih
    rw [wO_snd]
    obtain ⟨Lz, pr, ab⟩ := s
    simp only at hs; subst hs
    rcases q with R | z | mm | c
    · simp [wNxt]
    · simp [wNxt]
    · cases pr <;> simp [wNxt]
    · simp [wNxt]

lemma ab_final [DecidableEq Rs] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]
    (Rst : Rs) (c1s : C1) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg)
    (chal : M × M → C2) (tagf : M × M → Tg)
    (decf : List (RHD Rs M C1 C2) → RCT C1 C2 Tg → Option M)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (s : WS Rs M C1 C2) :
    (c.run (wO Rst c1s g h chal tagf decf) s).2.2.2 = true ↔
      (s.2.2 = true ∨ BadRun (wO Rst c1s g h chal tagf decf) (fun _ q => isQ Rst q) c s) := by
  induction c generalizing s with
  | ret a => simp [OComp.run, BadRun]
  | query q k ih =>
    simp only [OComp.run, BadRun]
    rw [ih]
    rw [wO_snd]
    obtain ⟨Lz, pr, ab⟩ := s
    rcases q with R | z | mm | c
    · simp only [wNxt, isQ, Bool.or_eq_true, decide_eq_true_eq]; tauto
    · simp only [wNxt, isQ, Bool.or_eq_true, decide_eq_true_eq]; tauto
    · cases pr <;> simp only [wNxt, isQ] <;> tauto
    · simp only [wNxt, isQ]; tauto

end RW

end CityFO

-- ===== RE =====

namespace CityFO

open Classical

section RW
variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}

lemma pr_mono [DecidableEq Rs] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]
    (Rst : Rs) (c1s : C1) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg)
    (chal : M × M → C2) (tagf : M × M → Tg)
    (decf : List (RHD Rs M C1 C2) → RCT C1 C2 Tg → Option M)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (s : WS Rs M C1 C2) (p : M × M)
    (hs : s.2.1 = some p) : (c.run (wO Rst c1s g h chal tagf decf) s).2.2.1 = some p := by
  induction c generalizing s with
  | ret a => exact hs
  | query q k ih =>
    simp only [OComp.run]
    apply ih
    rw [wO_snd]
    obtain ⟨Lz, pr, ab⟩ := s
    simp only at hs; subst hs
    rcases q with R | z | mm | c <;> rfl

lemma pr_agree [DecidableEq Rs] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]
    (Rst : Rs) (c1s : C1) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg)
    (chal1 chal2 chal3 : M × M → C2) (tagf1 tagf2 tagf3 : M × M → Tg)
    (decf : List (RHD Rs M C1 C2) → RCT C1 C2 Tg → Option M) (p : M × M)
    (hc : chal1 p = chal2 p) (ht : tagf1 p = tagf2 p)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (s : WS Rs M C1 C2)
    (hs : s.2.1 = none ∨ s.2.1 = some p)
    (h3 : s.2.1 = none → (c.run (wO Rst c1s g h chal3 tagf3 decf) s).2.2.1 = none ∨
        (c.run (wO Rst c1s g h chal3 tagf3 decf) s).2.2.1 = some p) :
    c.run (wO Rst c1s g h chal1 tagf1 decf) s = c.run (wO Rst c1s g h chal2 tagf2 decf) s := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih =>
    obtain ⟨Lz, pr, ab⟩ := s
    rcases hs with hs | hs <;> simp only at hs <;> subst hs
    · rcases q with R | z | mm | cc
      · exact ih _ _ (Or.inl rfl) (fun _ => h3 rfl)
      · exact ih _ _ (Or.inl rfl) (fun _ => h3 rfl)
      · have hp : ((k (.inr (.inr (.inl (some (c1s, chal3 mm, tagf3 mm)))))).run
            (wO Rst c1s g h chal3 tagf3 decf) (Lz, some mm, ab)).2.2.1 = none ∨
            ((k (.inr (.inr (.inl (some (c1s, chal3 mm, tagf3 mm)))))).run
            (wO Rst c1s g h chal3 tagf3 decf) (Lz, some mm, ab)).2.2.1 = some p := h3 rfl
        rw [pr_mono Rst c1s g h chal3 tagf3 decf _ (Lz, some mm, ab) mm rfl] at hp
        have hmm : mm = p := by
          rcases hp with hp | hp
          · cases hp
          · exact Option.some.inj hp
        subst hmm
        show (k (.inr (.inr (.inl (some (c1s, chal1 mm, tagf1 mm)))))).run _ (Lz, some mm, ab) =
          (k (.inr (.inr (.inl (some (c1s, chal2 mm, tagf2 mm)))))).run _ (Lz, some mm, ab)
        rw [hc, ht]
        exact ih _ _ (Or.inr rfl) (fun e => by cases e)
      · exact ih _ _ (Or.inl rfl) (fun _ => h3 rfl)
    · have heq : wO Rst c1s g h chal1 tagf1 decf (Lz, some p, ab) q =
          wO Rst c1s g h chal2 tagf2 decf (Lz, some p, ab) q := by
        rcases q with R | z | mm | cc
        · rfl
        · rfl
        · rfl
        · simp only [wO, Option.map_some, hc, ht]
      simp only [OComp.run]
      rw [heq]
      apply ih
      · right; rw [wO_snd]; rcases q with R | z | mm | cc <;> rfl
      · intro e; rw [wO_snd] at e; rcases q with R | z | mm | cc <;> simp [wNxt] at e

/-- The view of a run: `none` if aborted, else the output. -/
def Vr (r : Bool × WS Rs M C1 C2) : Option Bool := if r.2.2.2 = true then none else some r.1

def InvL (Rst : Rs) (s : WS Rs M C1 C2) : Prop := ∀ z ∈ s.1, z.1 ≠ Rst

lemma isQ_congr [DecidableEq Rs] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]
    (Rst : Rs) (c1s : C1) (g1 g2 : Rs → Ks) (h1 h2 : RHD Rs M C1 C2 → Tg)
    (chal1 chal2 : M × M → C2) (tagf1 tagf2 : M × M → Tg)
    (decf1 decf2 : List (RHD Rs M C1 C2) → RCT C1 C2 Tg → Option M)
    (Inv : WS Rs M C1 C2 → Prop)
    (hst : ∀ s q, Inv s → ¬ isQ Rst q →
      wO Rst c1s g1 h1 chal1 tagf1 decf1 s q = wO Rst c1s g2 h2 chal2 tagf2 decf2 s q ∧
        Inv (wO Rst c1s g1 h1 chal1 tagf1 decf1 s q).2)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (s : WS Rs M C1 C2)
    (hs : Inv s) :
    Vr (c.run (wO Rst c1s g1 h1 chal1 tagf1 decf1) s) =
      Vr (c.run (wO Rst c1s g2 h2 chal2 tagf2 decf2) s) := by
  have e1 := ab_final Rst c1s g1 h1 chal1 tagf1 decf1 c s
  have e2 := ab_final Rst c1s g2 h2 chal2 tagf2 decf2 c s
  have hb := BadRun_congr _ _ (isQ Rst) Inv hst c s hs
  by_cases hB : BadRun (wO Rst c1s g1 h1 chal1 tagf1 decf1) (fun _ q => isQ Rst q) c s
  · have a1 := e1.mpr (Or.inr hB)
    have a2 := e2.mpr (Or.inr (hb.mp hB))
    simp [Vr, a1, a2]
  · rw [run_congr _ _ (fun _ q => isQ Rst q) Inv hst c s hs hB]

lemma agree_offQ [DecidableEq Rs] [DecidableEq M] [DecidableEq C1] [DecidableEq C2]
    [DecidableEq Tg] (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK)
    (Rst : Rs) (c1s : C1) (g1 g2 : Rs → Ks) (h1 h2 : RHD Rs M C1 C2 → Tg)
    (chal : M × M → C2) (tagf : M × M → Tg)
    (hg : ∀ R, R ≠ Rst → g1 R = g2 R) (hh : ∀ z : RHD Rs M C1 C2, z.1 ≠ Rst → h1 z = h2 z)
    (s : WS Rs M C1 C2) (q : RQ Rs M C1 C2 Tg) (hs : InvL Rst s) (hq : ¬ isQ Rst q) :
    wO Rst c1s g1 h1 chal tagf (fun Lz c => logDec S g1 (mkLog E sk h1 Lz) c) s q =
      wO Rst c1s g2 h2 chal tagf (fun Lz c => logDec S g2 (mkLog E sk h2 Lz) c) s q ∧
      InvL Rst (wO Rst c1s g1 h1 chal tagf (fun Lz c => logDec S g1 (mkLog E sk h1 Lz) c) s q).2 := by
  obtain ⟨Lz, pr, ab⟩ := s
  rcases q with R | z | mm | cc
  · simp only [isQ] at hq
    exact ⟨by simp only [wO, hg R hq], hs⟩
  · simp only [isQ] at hq
    refine ⟨by simp only [wO, hh z hq], ?_⟩
    intro z' hz'
    change z' ∈ Lz ++ [z] at hz'
    simp only [List.mem_append, List.mem_singleton] at hz'
    rcases hz' with hz' | rfl
    · exact hs z' hz'
    · exact hq
  · cases pr <;> exact ⟨rfl, hs⟩
  · refine ⟨?_, hs⟩
    have hd : logDec S g1 (mkLog E sk h1 Lz) cc = logDec S g2 (mkLog E sk h2 Lz) cc := by
      apply Option.ext
      intro m
      rw [logDec_mk, logDec_mk]
      constructor
      · rintro ⟨R, e1, e2, e3, e4⟩
        have hR : R ≠ Rst := hs _ e3
        refine ⟨R, e1, by rw [← hg R hR]; exact e2, e3, by rw [← hh _ hR]; exact e4⟩
      · rintro ⟨R, e1, e2, e3, e4⟩
        have hR : R ≠ Rst := hs _ e3
        refine ⟨R, e1, by rw [hg R hR]; exact e2, e3, by rw [hh _ hR]; exact e4⟩
    simp only [wO, hd]

end RW

end CityFO

-- ===== RF =====

namespace CityFO

open Classical

lemma prob_prod_congr {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E : α × β → Prop) (F : α × γ → Prop)
    (h : ∀ a, prob (fun b => E (a, b)) = prob (fun c => F (a, c))) : prob E = prob F := by
  rw [prob_prod, prob_prod]; simp only [h]

section RW
variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}
variable [DecidableEq Rs] [DecidableEq M] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]

/-- The world `W'`: real `G`, `H`, challenge tag `h(P*)`, decryption from the `H`-log. -/
def W1 (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1) (β : Bool)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) :=
  wO Rst c1s g h (fun mm => S.enc (g Rst) (pick β mm))
    (fun mm => h (Rst, pick β mm, c1s, S.enc (g Rst) (pick β mm)))
    (fun Lz c => logDec S g (mkLog E sk h Lz) c)

/-- `W''`: independent symmetric key `k`, tag still `h(R*, m, c₁*, E_k(m))`. -/
def W2 (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1) (β : Bool)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (k : Ks) :=
  wO Rst c1s g h (fun mm => S.enc k (pick β mm))
    (fun mm => h (Rst, pick β mm, c1s, S.enc k (pick β mm)))
    (fun Lz c => logDec S g (mkLog E sk h Lz) c)

/-- `LW`: independent key `k` and tag `v`. -/
def LW (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1) (β : Bool)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (k : Ks) (v : Tg) :=
  wO Rst c1s g h (fun mm => S.enc k (pick β mm)) (fun _ => v)
    (fun Lz c => logDec S g (mkLog E sk h Lz) c)

def mask (Rst : Rs) (t0 : Tg) (h : RHD Rs M C1 C2 → Tg) : RHD Rs M C1 C2 → Tg :=
  fun z => if z.1 = Rst then t0 else h z

lemma mask_upd (Rst : Rs) (t0 : Tg) (h : RHD Rs M C1 C2 → Tg) (x : RHD Rs M C1 C2) (y : Tg)
    (hx : x.1 = Rst) : mask Rst t0 (Function.update h x y) = mask Rst t0 h := by
  funext z
  unfold mask
  by_cases hz : z.1 = Rst
  · simp [hz]
  · have : z ≠ x := by intro e; apply hz; rw [e, hx]
    simp [hz, Function.update_of_ne this]

lemma InvL_nil (Rst : Rs) : InvL Rst (([], none, false) : WS Rs M C1 C2) := by
  intro z hz; cases hz

lemma W1_W2 (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1)
    (β : Bool) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (k : Ks)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) :
    Vr (c.run (W1 E S sk Rst c1s β (Function.update g Rst k) h) ([], none, false)) =
      Vr (c.run (W2 E S sk Rst c1s β g h k) ([], none, false)) := by
  have e : W1 E S sk Rst c1s β (Function.update g Rst k) h =
      wO Rst c1s (Function.update g Rst k) h (fun mm => S.enc k (pick β mm))
        (fun mm => h (Rst, pick β mm, c1s, S.enc k (pick β mm)))
        (fun Lz c => logDec S (Function.update g Rst k) (mkLog E sk h Lz) c) := by
    simp only [W1, Function.update_self]
  rw [e, W2]
  exact isQ_congr Rst c1s _ _ _ _ _ _ _ _ _ _ (InvL Rst)
    (fun s q hs hq => agree_offQ E S sk Rst c1s _ _ _ _ _ _
      (fun R hR => Function.update_of_ne hR _ _) (fun _ _ => rfl) s q hs hq)
    c _ (InvL_nil Rst)

lemma slice_step [Fintype Rs] [Fintype M] [Fintype C1] [Fintype C2] [Fintype Tg] [Nonempty Tg]
    (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1)
    (β : Bool) (g : Rs → Ks) (k : Ks) (t0 : Tg) (p0 : M × M)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (P : Option Bool → Prop) :
    prob (fun h : RHD Rs M C1 C2 → Tg =>
      P (Vr (c.run (W2 E S sk Rst c1s β g h k) ([], none, false)))) =
    prob (fun x : (RHD Rs M C1 C2 → Tg) × Tg =>
      P (Vr (c.run (LW E S sk Rst c1s β g x.1 k x.2) ([], none, false)))) := by
  set s0 : WS Rs M C1 C2 := ([], none, false)
  let pfin : (RHD Rs M C1 C2 → Tg) → M × M := fun h =>
    ((c.run (LW E S sk Rst c1s β g (mask Rst t0 h) k t0) s0).2.2.1).getD p0
  let pt : (RHD Rs M C1 C2 → Tg) → RHD Rs M C1 C2 := fun h =>
    (Rst, pick β (pfin h), c1s, S.enc k (pick β (pfin h)))
  let Φ : (RHD Rs M C1 C2 → Tg) → Tg → Prop := fun h v =>
    P (Vr (c.run (LW E S sk Rst c1s β g (mask Rst t0 h) k v) s0))
  have hoff : ∀ h : RHD Rs M C1 C2 → Tg, ∀ z : RHD Rs M C1 C2, z.1 ≠ Rst →
      h z = mask Rst t0 h z := by
    intro h z hz; simp [mask, hz]
  -- W2 h ~ W2 with masked H
  have step1 : ∀ h, Vr (c.run (W2 E S sk Rst c1s β g h k) s0) =
      Vr (c.run (wO Rst c1s g (mask Rst t0 h) (fun mm => S.enc k (pick β mm))
        (fun mm => h (Rst, pick β mm, c1s, S.enc k (pick β mm)))
        (fun Lz c => logDec S g (mkLog E sk (mask Rst t0 h) Lz) c)) s0) := by
    intro h
    exact isQ_congr Rst c1s _ _ _ _ _ _ _ _ _ _ (InvL Rst)
      (fun s q hs hq => agree_offQ E S sk Rst c1s _ _ _ _ _ _
        (fun _ _ => rfl) (hoff h) s q hs hq) c _ (InvL_nil Rst)
  have step2 : ∀ h, c.run (wO Rst c1s g (mask Rst t0 h) (fun mm => S.enc k (pick β mm))
        (fun mm => h (Rst, pick β mm, c1s, S.enc k (pick β mm)))
        (fun Lz c => logDec S g (mkLog E sk (mask Rst t0 h) Lz) c)) s0 =
      c.run (LW E S sk Rst c1s β g (mask Rst t0 h) k (h (pt h))) s0 := by
    intro h
    refine pr_agree Rst c1s g (mask Rst t0 h) (fun mm => S.enc k (pick β mm))
      (fun mm => S.enc k (pick β mm)) (fun mm => S.enc k (pick β mm))
      (fun mm => h (Rst, pick β mm, c1s, S.enc k (pick β mm))) (fun _ => h (pt h))
      (fun _ => t0) (fun Lz c => logDec S g (mkLog E sk (mask Rst t0 h) Lz) c) (pfin h) rfl rfl
      c s0 (Or.inl rfl) ?_
    intro _
    change (c.run (LW E S sk Rst c1s β g (mask Rst t0 h) k t0) s0).2.2.1 = none ∨
      (c.run (LW E S sk Rst c1s β g (mask Rst t0 h) k t0) s0).2.2.1 = some (pfin h)
    simp only [pfin]
    cases (c.run (LW E S sk Rst c1s β g (mask Rst t0 h) k t0) s0).2.2.1 with
    | none => left; rfl
    | some p => right; rfl
  have step3 : ∀ h v, Φ h v ↔ P (Vr (c.run (LW E S sk Rst c1s β g h k v) s0)) := by
    intro h v
    simp only [Φ, LW]
    rw [isQ_congr Rst c1s _ _ _ _ _ _ _ _ _ _ (InvL Rst)
      (fun s q hs hq => agree_offQ E S sk Rst c1s g g (mask Rst t0 h) h _ _
        (fun _ _ => rfl) (fun z hz => (hoff h z hz).symm) s q hs hq) c _ (InvL_nil Rst)]
  have hsl := prob_slice_point (fun z : RHD Rs M C1 C2 => z.1 = Rst) pt (fun _ => rfl)
    (by intro h x y hx; simp only [pt, pfin, mask_upd Rst t0 h x y hx]) Φ
    (by intro h x y v hx; simp only [Φ, mask_upd Rst t0 h x y hx])
  have lhs : prob (fun h : RHD Rs M C1 C2 → Tg =>
      P (Vr (c.run (W2 E S sk Rst c1s β g h k) s0))) = prob (fun h => Φ h (h (pt h))) := by
    apply prob_congr; intro h
    rw [step1, step2]
  rw [lhs, hsl]
  apply prob_congr; intro x
  exact step3 x.1 x.2

lemma inner [Fintype Rs] [Fintype Ks] [Nonempty Ks] [Fintype M] [Nonempty M] [Fintype C1]
    [Fintype C2] [Fintype Tg] [Nonempty Tg]
    (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1) (β : Bool)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (P : Option Bool → Prop) :
    prob (fun gh : (Rs → Ks) × (RHD Rs M C1 C2 → Tg) =>
      P (Vr (c.run (W1 E S sk Rst c1s β gh.1 gh.2) ([], none, false)))) =
    prob (fun x : ((Rs → Ks) × Ks) × ((RHD Rs M C1 C2 → Tg) × Tg) =>
      P (Vr (c.run (LW E S sk Rst c1s β x.1.1 x.2.1 x.1.2 x.2.2) ([], none, false)))) := by
  have hR : prob (fun x : ((Rs → Ks) × Ks) × ((RHD Rs M C1 C2 → Tg) × Tg) =>
      P (Vr (c.run (LW E S sk Rst c1s β x.1.1 x.2.1 x.1.2 x.2.2) ([], none, false)))) =
      prob (fun x : ((Rs → Ks) × Ks) × (RHD Rs M C1 C2 → Tg) =>
        P (Vr (c.run (W2 E S sk Rst c1s β x.1.1 x.2 x.1.2) ([], none, false)))) := by
    symm
    apply prob_prod_congr
    intro gk
    exact slice_step E S sk Rst c1s β gk.1 gk.2 (Classical.arbitrary Tg)
      (Classical.arbitrary (M × M)) c P
  rw [hR]
  have h2 : prob (fun x : ((Rs → Ks) × Ks) × (RHD Rs M C1 C2 → Tg) =>
        P (Vr (c.run (W2 E S sk Rst c1s β x.1.1 x.2 x.1.2) ([], none, false)))) =
      prob (fun x : ((Rs → Ks) × Ks) × (RHD Rs M C1 C2 → Tg) =>
        P (Vr (c.run (W1 E S sk Rst c1s β (Function.update x.1.1 Rst x.1.2) x.2)
          ([], none, false)))) := by
    apply prob_congr; intro x; rw [W1_W2]
  rw [h2]
  let σ : (Rs → Ks) × Ks → (Rs → Ks) × Ks := fun gk => (Function.update gk.1 Rst gk.2, gk.1 Rst)
  have hσ : Function.Involutive σ := by
    intro gk
    simp only [σ, Function.update_self, Function.update_idem, Function.update_eq_self]
  have h3 := prob_equiv (Equiv.prodCongr hσ.toPerm (Equiv.refl (RHD Rs M C1 C2 → Tg)))
    (fun x : ((Rs → Ks) × Ks) × (RHD Rs M C1 C2 → Tg) =>
      P (Vr (c.run (W1 E S sk Rst c1s β x.1.1 x.2) ([], none, false))))
  simp only [Equiv.prodCongr_apply, Function.Involutive.coe_toPerm, Prod.map_fst,
    Prod.map_snd, Equiv.refl_apply, σ] at h3
  rw [h3]
  let e2 : ((Rs → Ks) × Ks) × (RHD Rs M C1 C2 → Tg) ≃ Ks × ((Rs → Ks) × (RHD Rs M C1 C2 → Tg)) :=
    { toFun := fun x => (x.1.2, (x.1.1, x.2))
      invFun := fun y => ((y.2.1, y.1), y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h4 := prob_equiv e2 (fun y : Ks × ((Rs → Ks) × (RHD Rs M C1 C2 → Tg)) =>
    P (Vr (c.run (W1 E S sk Rst c1s β y.2.1 y.2.2) ([], none, false))))
  rw [prob_marg_right (fun gh : (Rs → Ks) × (RHD Rs M C1 C2 → Tg) =>
    P (Vr (c.run (W1 E S sk Rst c1s β gh.1 gh.2) ([], none, false))))] at h4
  exact h4.symm

end RW

end CityFO

-- ===== RG =====

namespace CityFO

open Classical

section RW
variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}
variable [DecidableEq Rs] [DecidableEq M] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]

lemma react_real (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (pk : PK) (sk : SK)
    (Rst : Rs) (rst : RC) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (β : Bool)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) :
    (c.run (reactO E S g h pk sk (Rst, rst) β) none).1 =
      (c.run (wO Rst (E.enc pk Rst rst) g h (fun mm => S.enc (g Rst) (pick β mm))
        (fun mm => h (Rst, pick β mm, E.enc pk Rst rst, S.enc (g Rst) (pick β mm)))
        (fun _ c => reactDec E S g h sk c)) ([], none, false)).1 := by
  refine (run_rel _ _ (fun st (s : WS Rs M C1 C2) => st = s.2.1.map (fun mm =>
    (E.enc pk Rst rst, S.enc (g Rst) (pick β mm),
      h (Rst, pick β mm, E.enc pk Rst rst, S.enc (g Rst) (pick β mm))))) ?_ c none _ rfl).1
  intro st s q hrel
  obtain ⟨Lz, pr, ab⟩ := s
  simp only at hrel
  subst hrel
  rcases q with R | z | mm | cc
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · cases pr <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The `redSE` world is the log world with a constant tag. -/
lemma se_rel (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (ts : Tg) (chal : M × M → C2)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) :
    let r1 := c.run (seO E S g h sk Rst c1s ts chal) (none, [], false, none)
    let r2 := c.run (wO Rst c1s g h chal (fun _ => ts)
      (fun Lz c => logDec S g (mkLog E sk h Lz) c)) ([], none, false)
    r1.1 = r2.1 ∧ r1.2.2.2.1 = r2.2.2.2 ∧ r1.2.2.2.2 = r2.2.2.1 := by
  have := run_rel (seO E S g h sk Rst c1s ts chal) (wO Rst c1s g h chal (fun _ => ts)
      (fun Lz c => logDec S g (mkLog E sk h Lz) c))
    (fun s1 s2 => s1.1 = s2.2.1.map (fun mm => (c1s, chal mm, ts)) ∧
      s1.2.1 = mkLog E sk h s2.1 ∧ s1.2.2.1 = s2.2.2 ∧ s1.2.2.2 = s2.2.1) ?_ c
    (none, [], false, none) ([], none, false) ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨this.1, this.2.2.2.1, this.2.2.2.2⟩
  intro s1 s2 q hrel
  obtain ⟨st, L, ab, pr⟩ := s1
  obtain ⟨Lz, pr', ab'⟩ := s2
  obtain ⟨h1, h2, h3, h4⟩ := hrel
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rcases q with R | z | mm | cc
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    show mkLog E sk h Lz ++ [(z, h z, decide (E.dec sk z.2.2.1 = some z.1))] =
      mkLog E sk h (Lz ++ [z])
    simp [mkLog]
  · cases pr <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The `redOW` simulation is the log world, and records `R*` exactly on abort. -/
lemma ow_rel (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (Rst : Rs) (c1s : C1)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (ks : Ks) (ts : Tg) (b : Bool) (g0 : PEmpty → Unit)
    (hdec : E.dec sk c1s = some Rst)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) :
    let r1 := c.run (fun s q => (owH S g h c1s ks ts b s q).eval (owO (const0 E) g0 sk c1s))
      (none, [], none)
    let r2 := c.run (LW E S sk Rst c1s b g h ks ts) ([], none, false)
    r1.1 = r2.1 ∧ r1.2.2.2 = (if r2.2.2.2 = true then some Rst else none) := by
  have hpc : ∀ R : Rs, decide ((const0 E g0).dec sk c1s = some R) = decide (R = Rst) := by
    intro R
    simp only [const0, hdec, Option.some.injEq]
    exact decide_eq_decide.mpr eq_comm
  have := run_rel (fun s q => (owH S g h c1s ks ts b s q).eval (owO (const0 E) g0 sk c1s))
    (LW E S sk Rst c1s b g h ks ts)
    (fun s1 s2 => s1.1 = s2.2.1.map (fun mm => (c1s, S.enc ks (pick b mm), ts)) ∧
      s1.2.1 = mkLog E sk h s2.1 ∧ s1.2.2 = (if s2.2.2 = true then some Rst else none)) ?_ c
    (none, [], none) ([], none, false) ⟨rfl, rfl, rfl⟩
  · exact ⟨this.1, this.2.2.2⟩
  intro s1 s2 q hrel
  obtain ⟨st, L, f⟩ := s1
  obtain ⟨Lz, pr, ab⟩ := s2
  obtain ⟨h1, h2, h3⟩ := hrel
  simp only at h1 h2 h3
  subst h1 h2 h3
  rcases q with R | z | mm | cc
  · refine ⟨rfl, rfl, rfl, ?_⟩
    show upd (if ab = true then some Rst else none) R
        (decide ((const0 E g0).dec sk c1s = some R)) =
      if (ab || decide (R = Rst)) = true then some Rst else none
    rw [hpc]
    cases ab <;> by_cases hR : R = Rst <;> simp [upd, hR]
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · show mkLog E sk h Lz ++ [(z, h z, decide ((const0 E g0).dec sk z.2.2.1 = some z.1))] =
        mkLog E sk h (Lz ++ [z])
      simp [mkLog]
    · show upd (if ab = true then some Rst else none) z.1
          (decide ((const0 E g0).dec sk c1s = some z.1)) =
        if (ab || decide (z.1 = Rst)) = true then some Rst else none
      rw [hpc]
      cases ab <;> by_cases hR : z.1 = Rst <;> simp [upd, hR]
  · cases pr <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

end RW

end CityFO

-- ===== RH =====

namespace CityFO

open Classical

section RW
variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}
variable [Fintype KC] [Nonempty KC] [Fintype RC] [Nonempty RC] [Fintype Rs] [DecidableEq Rs]
  [Nonempty Rs] [Fintype Ks] [Nonempty Ks] [Fintype M] [DecidableEq M] [Nonempty M]
  [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2] [Fintype Tg] [DecidableEq Tg]
  [Nonempty Tg]

lemma redOW_bounded (S : SE Ks M C2) (qG qH : ℕ)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool)
    (hG : A.Bounded rIsG qG) (hH : A.Bounded rIsH qH) :
    (redOW S A).Bounded owIsG 0 ∧ (redOW S A).Bounded owIsP (qG + 2 * qH) ∧
      (redOW S A).Bounded owIsV 0 := by
  have gen : ∀ (p : OWQ PEmpty Rs C1 → Bool) (a b : ℕ),
      (∀ (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (c1s : C1) (ks : Ks) (ts : Tg) (bb : Bool)
        (s : Option (RCT C1 C2 Tg) × List (RHD Rs M C1 C2 × Tg × Bool) × Option Rs)
        (q : RQ Rs M C1 C2 Tg), (owH S g h c1s ks ts bb s q).Bounded p
          ((if rIsG q then a else 0) + (if rIsH q then b else 0))) →
      (redOW S A).Bounded p (a * qG + b * qH) := by
    intro p a b hh ω i
    have := OComp.bounded_bind (p := p) _ (fun pr => (OComp.ret (pr.2.2.2.getD ω.2.2.2.2.2.2) :
        OComp (OWQ PEmpty Rs C1) (OWR Unit) Rs))
      (OComp.bounded_sim _ p rIsG rIsH a b (hh ω.2.1 ω.2.2.1 i.2 ω.2.2.2.1
        ω.2.2.2.2.1 ω.2.2.2.2.2.1) (A.comp ω.1 i.1) qG qH (hG _ _) (hH _ _)
        (none, [], none)) (fun _ => OComp.bounded_ret (p := p) _ 0)
    rw [Nat.add_zero] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · have := gen owIsG 0 0 (by
      intro g h c1s ks ts bb ⟨st, L, f⟩ q
      rcases q with R | z | mm | cc
      · simp [owH, OComp.Bounded, owIsG]
      · simp [owH, OComp.Bounded, owIsG]
      · cases st <;> simp [owH, OComp.Bounded]
      · simp [owH, OComp.Bounded])
    simpa using this
  · have := gen owIsP 1 2 (by
      intro g h c1s ks ts bb ⟨st, L, f⟩ q
      rcases q with R | z | mm | cc
      · simp [owH, OComp.Bounded, owIsP, rIsG, rIsH]
      · simp [owH, OComp.Bounded, owIsP, rIsG, rIsH]
      · cases st <;> simp [owH, OComp.Bounded]
      · simp [owH, OComp.Bounded])
    simpa using this
  · have := gen owIsV 0 0 (by
      intro g h c1s ks ts bb ⟨st, L, f⟩ q
      rcases q with R | z | mm | cc
      · simp [owH, OComp.Bounded, owIsV]
      · simp [owH, OComp.Bounded, owIsV]
      · cases st <;> simp [owH, OComp.Bounded]
      · simp [owH, OComp.Bounded])
    simpa using this

/-- The view of the independent-key log world on coins `(ω, kc, R*, r*, (g, k), (h, ts))`. -/
def lwV (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (β : Bool)
    (x : A.Ω × KC × Rs × RC × ((Rs → Ks) × Ks) × ((RHD Rs M C1 C2 → Tg) × Tg)) : Option Bool :=
  Vr ((A.comp x.1 (E.keygen x.2.1).1).run
    (LW E S (E.keygen x.2.1).2 x.2.2.1 (E.enc (E.keygen x.2.1).1 x.2.2.1 x.2.2.2.1) β
      x.2.2.2.2.1.1 x.2.2.2.2.2.1 x.2.2.2.2.1.2 x.2.2.2.2.2.2) ([], none, false))

/-- The run of `W'` on the coins of the REACT game. -/
def w1R (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (β : Bool)
    (w : A.Ω × KC × Rs × RC × (Rs → Ks) × (RHD Rs M C1 C2 → Tg)) : Bool × WS Rs M C1 C2 :=
  (A.comp w.1 (E.keygen w.2.1).1).run
    (W1 E S (E.keygen w.2.1).2 w.2.2.1 (E.enc (E.keygen w.2.1).1 w.2.2.1 w.2.2.2.1) β
      w.2.2.2.2.1 w.2.2.2.2.2) ([], none, false)

lemma lift (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (β : Bool)
    (P : Option Bool → Prop) :
    prob (fun w : A.Ω × KC × Rs × RC × (Rs → Ks) × (RHD Rs M C1 C2 → Tg) =>
      P (Vr (w1R E S A β w))) = prob (fun x => P (lwV E S A β x)) := by
  apply prob_prod_congr; intro ω
  apply prob_prod_congr; intro kc
  apply prob_prod_congr; intro R
  apply prob_prod_congr; intro r
  exact inner E S (E.keygen kc).2 R (E.enc (E.keygen kc).1 R r) β
    (A.comp ω (E.keygen kc).1) P

lemma dbound (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (qD : ℕ)
    (hD : A.Bounded rIsD qD) (β : Bool) :
    |prob (fun w => reactOut E S A β w = true) -
      prob (fun w => (w1R E S A β w).1 = true)| ≤ (qD : ℝ) / Fintype.card Tg := by
  have hd : (0 : ℝ) ≤ (qD : ℝ) / Fintype.card Tg := by positivity
  refine le_trans (abs_prob_sub_le _ _ (fun w : A.Ω × KC × Rs × RC × (Rs → Ks) ×
      (RHD Rs M C1 C2 → Tg) =>
    BadRun (W1 E S (E.keygen w.2.1).2 w.2.2.1 (E.enc (E.keygen w.2.1).1 w.2.2.1 w.2.2.2.1) β
      w.2.2.2.2.1 w.2.2.2.2.2)
      (badD E S w.2.2.2.2.1 (E.keygen w.2.1).2 (fun mm => (w.2.2.1, pick β mm,
        E.enc (E.keygen w.2.1).1 w.2.2.1 w.2.2.2.1, S.enc (w.2.2.2.2.1 w.2.2.1) (pick β mm)))
        w.2.2.2.2.2)
      (A.comp w.1 (E.keygen w.2.1).1) ([], none, false)) ?_) ?_
  · rintro ⟨ω, kc, R, r, g, h⟩ hB
    simp only [reactOut, w1R]
    rw [react_real]
    rw [run_congr (W1 E S (E.keygen kc).2 R (E.enc (E.keygen kc).1 R r) β g h) _ _
      (fun _ => True) (fun s q _ hb => ⟨real_W_agree E S (E.keygen kc).2 R
        (E.enc (E.keygen kc).1 R r) g h β s q hb, trivial⟩) _ _ trivial hB]
  · refine prob_prod_le _ _ hd (fun ω => ?_)
    refine prob_prod_le _ _ hd (fun kc => ?_)
    refine prob_prod_le _ _ hd (fun R => ?_)
    refine prob_prod_le _ _ hd (fun r => ?_)
    refine prob_prod_le _ _ hd (fun g => ?_)
    exact Bd_bound E S (E.keygen kc).2 R (E.enc (E.keygen kc).1 R r) g β
      (A.comp ω (E.keygen kc).1) qD (hD _ _)

lemma se_point (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (R : Rs) (c1s : C1)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (ts : Tg) (m0 : M) (k : Ks) (β : Bool)
    (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) :
    (!(c.run (seO E S g h sk R c1s ts (fun _ => S.enc k (pick β
        (((c.run (seO E S g h sk R c1s ts (fun mm => S.enc (g R) mm.1))
          (none, [], false, none)).2.2.2.2).getD (m0, m0)))))
        (none, [], false, none)).2.2.2.1 &&
      (c.run (seO E S g h sk R c1s ts (fun _ => S.enc k (pick β
        (((c.run (seO E S g h sk R c1s ts (fun mm => S.enc (g R) mm.1))
          (none, [], false, none)).2.2.2.2).getD (m0, m0)))))
        (none, [], false, none)).1) = true ↔
    Vr (c.run (LW E S sk R c1s β g h k ts) ([], none, false)) = some true := by
  obtain ⟨_, _, s3⟩ := se_rel E S sk R c1s g h ts (fun mm => S.enc (g R) mm.1) c
  rw [s3]
  obtain ⟨p, hp⟩ : ∃ p, p = ((c.run (wO R c1s g h (fun mm => S.enc (g R) mm.1) (fun _ => ts)
      (fun Lz c => logDec S g (mkLog E sk h Lz) c)) ([], none, false)).2.2.1).getD (m0, m0) :=
    ⟨_, rfl⟩
  rw [← hp]
  obtain ⟨o1, a1, _⟩ := se_rel E S sk R c1s g h ts (fun _ => S.enc k (pick β p)) c
  rw [o1, a1]
  have hrun := pr_agree R c1s g h (fun mm => S.enc k (pick β mm)) (fun _ => S.enc k (pick β p))
    (fun mm => S.enc (g R) mm.1) (fun _ => ts) (fun _ => ts) (fun _ => ts)
    (fun Lz c => logDec S g (mkLog E sk h Lz) c) p rfl rfl c ([], none, false) (Or.inl rfl)
    (fun _ => by
      rw [hp]
      generalize (c.run (wO R c1s g h (fun mm => S.enc (g R) mm.1) (fun _ => ts)
        (fun Lz c => logDec S g (mkLog E sk h Lz) c)) ([], none, false)).2.2.1 = o
      cases o <;> simp)
  rw [LW, hrun]
  generalize c.run (wO R c1s g h (fun _ => S.enc k (pick β p)) (fun _ => ts)
    (fun Lz c => logDec S g (mkLog E sk h Lz) c)) ([], none, false) = x
  obtain ⟨o, Lz, pr, ab⟩ := x
  cases o <;> cases ab <;> simp [Vr]

lemma se_eq (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (β : Bool) :
    prob (fun w : (redSE E S A).Ω × Ks =>
      (redSE E S A).guess w.1 (S.enc w.2 (pick β ((redSE E S A).choose w.1))) = true) =
    prob (fun x => lwV E S A β x = some true) := by
  let e : (A.Ω × KC × Rs × RC × (Rs → Ks) × (RHD Rs M C1 C2 → Tg) × Tg × M) × Ks ≃
      (A.Ω × KC × Rs × RC × ((Rs → Ks) × Ks) × ((RHD Rs M C1 C2 → Tg) × Tg)) × M :=
    { toFun := fun w => ((w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2.1, (w.1.2.2.2.2.1, w.2),
        (w.1.2.2.2.2.2.1, w.1.2.2.2.2.2.2.1)), w.1.2.2.2.2.2.2.2)
      invFun := fun y => ((y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.1.2.2.2.2.1.1,
        y.1.2.2.2.2.2.1, y.1.2.2.2.2.2.2, y.2), y.1.2.2.2.2.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have key : ∀ w : (A.Ω × KC × Rs × RC × (Rs → Ks) × (RHD Rs M C1 C2 → Tg) × Tg × M) × Ks,
      (redSE E S A).guess w.1 (S.enc w.2 (pick β ((redSE E S A).choose w.1))) = true ↔
        lwV E S A β (e w).1 = some true := by
    rintro ⟨⟨ω, kc, R, r, g, h, ts, m0⟩, k⟩
    exact se_point E S (E.keygen kc).2 R (E.enc (E.keygen kc).1 R r) g h ts m0 k β
      (A.comp ω (E.keygen kc).1)
  have h1 := prob_congr key
  rw [prob_equiv e (fun y => lwV E S A β y.1 = some true),
    prob_margL (fun x => lwV E S A β x = some true)] at h1
  exact h1

end RW

end CityFO

-- ===== RI =====

namespace CityFO

open Classical

section RW
variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}
variable [Fintype KC] [Nonempty KC] [Fintype RC] [Nonempty RC] [Fintype Rs] [DecidableEq Rs]
  [Nonempty Rs] [Fintype Ks] [Nonempty Ks] [Fintype M] [DecidableEq M] [Nonempty M]
  [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2] [Fintype Tg] [DecidableEq Tg]
  [Nonempty Tg]

lemma ow_point (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (sk : SK) (R : Rs) (c1s : C1)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (ks : Ks) (ts : Tg) (b : Bool) (R0 : Rs)
    (g0 : PEmpty → Unit) (c : OComp (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool)
    (hab : Vr (c.run (LW E S sk R c1s b g h ks ts) ([], none, false)) = none) :
    ((OComp.sim (owH S g h c1s ks ts b) c (none, [], none)).bind
        (fun p => (OComp.ret (p.2.2.2.getD R0) : OComp (OWQ PEmpty Rs C1) (OWR Unit) Rs))).eval
        (owO (const0 E) g0 sk c1s) = R ∨
      E.dec sk c1s ≠ some R := by
  by_cases hdec : E.dec sk c1s = some R
  · left
    rw [OComp.eval_bind, OComp.eval_sim]
    obtain ⟨_, hf⟩ := ow_rel E S sk R c1s g h ks ts b g0 hdec c
    have hab' : (c.run (LW E S sk R c1s b g h ks ts) ([], none, false)).2.2.2 = true := by
      unfold Vr at hab
      by_contra hn
      rw [if_neg hn] at hab
      cases hab
    simp only [OComp.eval_ret]
    rw [hf, if_pos hab']
    rfl
  · right; exact hdec

lemma ow_bound (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) :
    prob (fun x => lwV E S A false x = none) + prob (fun x => lwV E S A true x = none) ≤
      2 * advOW (const0 E) (redOW S A) + 2 * failAvg (const0 E) := by
  let Y := A.Ω × KC × Rs × RC × ((Rs → Ks) × Ks) × ((RHD Rs M C1 C2 → Tg) × Tg)
  let e : (A.Ω × (Rs → Ks) × (RHD Rs M C1 C2 → Tg) × Ks × Tg × Bool × Rs) ×
      (PEmpty.{1} → Unit) × KC × Rs × RC ≃ Bool × (Y × (Rs × (PEmpty.{1} → Unit))) :=
    { toFun := fun w => (w.1.2.2.2.2.2.1, ((w.1.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2,
        (w.1.2.1, w.1.2.2.2.1), (w.1.2.2.1, w.1.2.2.2.2.1)), (w.1.2.2.2.2.2.2, w.2.1)))
      invFun := fun y => ((y.2.1.1, y.2.1.2.2.2.2.1.1, y.2.1.2.2.2.2.2.1, y.2.1.2.2.2.2.1.2,
        y.2.1.2.2.2.2.2.2, y.1, y.2.2.1), y.2.2.2, y.2.1.2.1, y.2.1.2.2.1, y.2.1.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let AB : (A.Ω × (Rs → Ks) × (RHD Rs M C1 C2 → Tg) × Ks × Tg × Bool × Rs) ×
      (PEmpty.{1} → Unit) × KC × Rs × RC → Prop := fun w => lwV E S A (e w).1 (e w).2.1 = none
  have hAB : prob AB = (prob (fun x => lwV E S A false x = none) +
      prob (fun x => lwV E S A true x = none)) / 2 := by
    have h1 := prob_equiv e (fun y => lwV E S A y.1 y.2.1 = none)
    rw [prob_prod (fun y : Bool × (Y × (Rs × (PEmpty.{1} → Unit))) =>
      lwV E S A y.1 y.2.1 = none)] at h1
    simp only [Fintype.sum_bool, Fintype.card_bool] at h1
    rw [prob_margL (fun x => lwV E S A true x = none),
      prob_margL (fun x => lwV E S A false x = none)] at h1
    rw [show prob AB = _ from h1]
    push_cast; ring
  have hwin : prob AB ≤ advOW (const0 E) (redOW S A) + failAvg (const0 E) := by
    have hf : prob (fun w : (redOW S A).Ω × (PEmpty.{1} → Unit) × KC × Rs × RC =>
        (const0 E w.2.1).dec ((const0 E w.2.1).keygen w.2.2.1).2
          ((const0 E w.2.1).enc ((const0 E w.2.1).keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)
          ≠ some w.2.2.2.1) = failAvg (const0 E) := by
      unfold failAvg
      exact prob_marg_right (α := (redOW S A).Ω) (fun w : (PEmpty.{1} → Unit) × KC × Rs × RC =>
        (const0 E w.1).dec ((const0 E w.1).keygen w.2.1).2
          ((const0 E w.1).enc ((const0 E w.1).keygen w.2.1).1 w.2.2.1 w.2.2.2) ≠ some w.2.2.1)
    unfold advOW
    rw [← hf]
    refine le_trans (prob_mono ?_) (prob_or_le _ _)
    rintro ⟨⟨ω, g, h, ks, ts, b, R0⟩, g0, kc, m, r⟩ hw
    exact ow_point E S (E.keygen kc).2 m (E.enc (E.keygen kc).1 m r) g h ks ts b R0 g0
      (A.comp ω (E.keygen kc).1) hw
  linarith

theorem react' (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (qG qH qD : ℕ)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool)
    (hG : A.Bounded rIsG qG) (hH : A.Bounded rIsH qH) (hD : A.Bounded rIsD qD) :
    (redOW S A).Bounded owIsG 0 ∧ (redOW S A).Bounded owIsP (qG + 2 * qH) ∧
      (redOW S A).Bounded owIsV 0 ∧
      advREACT E S A ≤
        2 * advOW (const0 E) (redOW S A) + advOT S (redSE E S A) +
          2 * (qD : ℝ) / Fintype.card Tg + 2 * failAvg (const0 E) := by
  obtain ⟨b1, b2, b3⟩ := redOW_bounded S qG qH A hG hH
  refine ⟨b1, b2, b3, ?_⟩
  have hlo : ∀ β, prob (fun x => lwV E S A β x = some true) ≤
      prob (fun w => (w1R E S A β w).1 = true) := by
    intro β
    have hL : prob (fun w => Vr (w1R E S A β w) = some true) =
        prob (fun x => lwV E S A β x = some true) := lift E S A β (fun o => o = some true)
    rw [← hL]
    apply prob_mono
    intro w hw
    unfold Vr at hw
    split_ifs at hw
    exact Option.some.inj hw
  have hhi : ∀ β, prob (fun w => (w1R E S A β w).1 = true) ≤
      prob (fun x => lwV E S A β x = some true) + prob (fun x => lwV E S A β x = none) := by
    intro β
    have hL : prob (fun w => Vr (w1R E S A β w) = some true) =
        prob (fun x => lwV E S A β x = some true) := lift E S A β (fun o => o = some true)
    have hL' : prob (fun w => Vr (w1R E S A β w) = none) =
        prob (fun x => lwV E S A β x = none) := lift E S A β (fun o => o = none)
    rw [← hL, ← hL']
    refine le_trans (prob_mono ?_) (prob_or_le _ _)
    intro w hw
    unfold Vr
    split_ifs
    · right; rfl
    · left; rw [hw]
  have hd0 := dbound E S A qD hD false
  have hd1 := dbound E S A qD hD true
  have hlo0 := hlo false
  have hlo1 := hlo true
  have hhi0 := hhi false
  have hhi1 := hhi true
  have hOW := ow_bound E S A
  have hse0 := se_eq E S A false
  have hse1 := se_eq E S A true
  have hOT : advOT S (redSE E S A) = |prob (fun x => lwV E S A false x = some true) -
      prob (fun x => lwV E S A true x = some true)| := by
    unfold advOT
    rw [← hse0, ← hse1]
    rfl
  have hA0 := prob_nonneg (fun x => lwV E S A false x = none)
  have hA1 := prob_nonneg (fun x => lwV E S A true x = none)
  have hT1 := le_abs_self (prob (fun x => lwV E S A false x = some true) -
      prob (fun x => lwV E S A true x = some true))
  have hT2 := neg_abs_le (prob (fun x => lwV E S A false x = some true) -
      prob (fun x => lwV E S A true x = some true))
  rw [abs_le] at hd0 hd1
  have h2 : 2 * (qD : ℝ) / Fintype.card Tg = 2 * ((qD : ℝ) / Fintype.card Tg) := by ring
  rw [h2, hOT]
  unfold advREACT
  rw [abs_le]
  constructor <;> linarith [hd0.1, hd0.2, hd1.1, hd1.2]

end RW

end CityFO

open CityFO in
theorem solution {KC RC PK SK Rs C1 Ks M C2 Tg : Type} [Fintype KC] [Nonempty KC] [Fintype RC]
    [Nonempty RC] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] [Fintype Ks] [Nonempty Ks]
    [Fintype M] [DecidableEq M] [Nonempty M] [Fintype C1] [DecidableEq C1] [Fintype C2]
    [DecidableEq C2] [Fintype Tg] [DecidableEq Tg] [Nonempty Tg]
    (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (qG qH qD : ℕ)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool)
    (hG : A.Bounded rIsG qG) (hH : A.Bounded rIsH qH) (hD : A.Bounded rIsD qD) :
    (redOW S A).Bounded owIsG 0 ∧ (redOW S A).Bounded owIsP (qG + 2 * qH) ∧
      (redOW S A).Bounded owIsV 0 ∧
      advREACT E S A ≤
        2 * advOW (const0 E) (redOW S A) + advOT S (redSE E S A) +
          2 * (qD : ℝ) / Fintype.card Tg + 2 * failAvg (const0 E) := by
  apply CityFO.react' <;> assumption
