-- Prove2me | solution 1 for CityFO.fo_explicit
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:20.846854+00:00
-- url     : https://prove2.me/submissions/413fc277-4d05-49b8-9015-2a686eca7513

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

-- ===== TB =====

namespace CityFO

open Classical

section T
variable {KC RC PK SK M CT : Type}

def failT [DecidableEq M] (E : PKE KC RC PK SK M CT) (kc : KC) (m : M) (r : RC) : Prop :=
  E.dec (E.keygen kc).2 (E.enc (E.keygen kc).1 m r) ≠ some m

def badT [DecidableEq M] [DecidableEq CT] (E : PKE KC RC PK SK M CT) (kc : KC) (ms : M) (cs : CT)
    (G : M → RC) : List M → OWQ M M CT → Prop
  | L, .inl m => m ∉ L ∧ m ≠ ms ∧ failT E kc m (G m)
  | L, .inr (.inl mc) => mc.1 ∉ L ∧ mc.1 ≠ ms ∧ failT E kc mc.1 (G mc.1)
  | L, .inr (.inr c) => c ≠ cs ∧ ∃ m', E.dec (E.keygen kc).2 c = some m' ∧
      E.enc (E.keygen kc).1 m' (G m') = c ∧ m' ∉ L ∧ m' ≠ ms

def nextL : List M → OWQ M M CT → List M
  | L, .inl m => L ++ [m]
  | L, .inr (.inl mc) => L ++ [mc.1]
  | L, .inr (.inr _) => L

lemma tSim_snd [DecidableEq CT] (E : PKE KC RC PK SK M CT) (G : M → RC) (pk : PK) (cs : CT)
    (L : List M) (q : OWQ M M CT) : (tSimO E G pk cs L q).2 = nextL L q := by
  rcases q with m | mc | c <;> rfl

lemma subset_nextL (L : List M) (q : OWQ M M CT) : ∀ x ∈ L, x ∈ nextL L q := by
  intro x hx; rcases q with m | mc | c <;> simp [nextL, hx]

/-- The real OW-PCVA oracle of `T[E, G]`, with the same state as `tSimO`. -/
def realTr [DecidableEq M] [DecidableEq CT] (E : PKE KC RC PK SK M CT) (kc : KC) (cs : CT)
    (G : M → RC) : List M → OWQ M M CT → OWR RC × List M :=
  fun L q => (owO (TF E) G ((TF E G).keygen kc).2 cs q, nextL L q)

lemma T_dec_eq [DecidableEq CT] (E : PKE KC RC PK SK M CT) (G : M → RC) (pk : PK) (sk : SK)
    (c : CT) (m : M) :
    (T E G).dec (pk, sk) c = some m ↔ E.dec sk c = some m ∧ E.enc pk m (G m) = c := by
  simp only [T, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨m', h1, h2⟩
    split_ifs at h2 with h3
    · cases h2; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨m, h1, by simp [h2]⟩

lemma T_dec_isSome [DecidableEq CT] (E : PKE KC RC PK SK M CT) (G : M → RC) (pk : PK) (sk : SK)
    (c : CT) :
    ((T E G).dec (pk, sk) c).isSome = true ↔ ∃ m, E.dec sk c = some m ∧ E.enc pk m (G m) = c := by
  rw [Option.isSome_iff_exists]
  simp only [T_dec_eq]

lemma sim_real_agree [DecidableEq M] [DecidableEq CT] (E : PKE KC RC PK SK M CT) (kc : KC)
    (ms : M) (G : M → RC) (hms : ¬ failT E kc ms (G ms)) (L : List M)
    (hL : ∀ m ∈ L, ¬ failT E kc m (G m)) (q : OWQ M M CT)
    (hb : ¬ badT E kc ms (E.enc (E.keygen kc).1 ms (G ms)) G L q) :
    tSimO E G (E.keygen kc).1 (E.enc (E.keygen kc).1 ms (G ms)) L q =
      realTr E kc (E.enc (E.keygen kc).1 ms (G ms)) G L q ∧
      ∀ m ∈ nextL L q, ¬ failT E kc m (G m) := by
  have key : ∀ m, m ∈ L ∨ m = ms → ¬ failT E kc m (G m) := by
    rintro m (h | h)
    · exact hL m h
    · subst h; exact hms
  have fresh : ∀ m, ¬ (m ∉ L ∧ m ≠ ms ∧ failT E kc m (G m)) → ¬ failT E kc m (G m) := by
    intro m hm
    by_cases h : m ∈ L ∨ m = ms
    · exact key m h
    · push Not at h; exact fun hf => hm ⟨h.1, h.2, hf⟩
  rcases q with m | ⟨m, c⟩ | c
  · refine ⟨rfl, ?_⟩
    intro x hx
    simp only [nextL, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact hL x hx
    · subst hx; exact fresh x hb
  · have hm : ¬ failT E kc m (G m) := fresh m hb
    refine ⟨?_, ?_⟩
    · simp only [tSimO, realTr, owO, nextL, Prod.mk.injEq, and_true]
      congr 1
      simp only [failT, not_not] at hm
      apply decide_eq_decide.mpr
      show _ ↔ (T E G).dec ((E.keygen kc).1, (E.keygen kc).2) c = some m
      rw [T_dec_eq]
      constructor
      · intro hc; subst hc; exact ⟨hm, rfl⟩
      · exact fun h => h.2
    · intro x hx
      simp only [nextL, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hL x hx
      · subst hx; exact hm
  · refine ⟨?_, fun x hx => hL x hx⟩
    simp only [tSimO, realTr, owO, nextL, Prod.mk.injEq, and_true]
    congr 1
    by_cases hc : c = E.enc (E.keygen kc).1 ms (G ms)
    · simp [hc]
    have hc' : decide (c ≠ E.enc (E.keygen kc).1 ms (G ms)) = true := by simp [hc]
    rw [Bool.decide_and, hc', Bool.true_and, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    show _ ↔ ((T E G).dec ((E.keygen kc).1, (E.keygen kc).2) c).isSome = true
    rw [T_dec_isSome]
    simp only [badT, not_and, not_exists] at hb
    constructor
    · rintro ⟨m, hmL, hme⟩
      have := hL m hmL
      simp only [failT, not_not] at this
      rw [hme] at this
      exact ⟨m, this, hme⟩
    · rintro ⟨m', hd, he⟩
      refine ⟨m', ?_, he⟩
      by_contra hn
      have h4 : m' = ms := not_not.mp (hb hc m' hd he hn)
      rw [h4] at he
      exact hc he.symm

end T

end CityFO

-- ===== TC =====

namespace CityFO

open Classical

section T
variable {KC RC PK SK M CT : Type}

lemma tSim_fst_update [DecidableEq M] [DecidableEq CT] (E : PKE KC RC PK SK M CT) (G : M → RC)
    (pk : PK) (cs : CT) (L : List M) (q : OWQ M M CT) (x : M) (y : RC)
    (hx : x ∉ nextL L q) :
    (tSimO E (Function.update G x y) pk cs L q).1 = (tSimO E G pk cs L q).1 := by
  rcases q with m | ⟨m, c⟩ | c
  · have : m ≠ x := by intro h; apply hx; simp [nextL, h]
    simp [tSimO, Function.update_of_ne this]
  · have : m ≠ x := by intro h; apply hx; simp [nextL, h]
    simp [tSimO, Function.update_of_ne this]
  · have : L.any (fun m => decide (E.enc pk m (Function.update G x y m) = c)) =
        L.any (fun m => decide (E.enc pk m (G m) = c)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm, h⟩
        have : m ≠ x := by intro h; apply hx; simp only [nextL]; rw [← h]; exact hm
        rw [Function.update_of_ne this] at h; exact ⟨m, hm, h⟩
      · rintro ⟨m, hm, h⟩
        have : m ≠ x := by intro h; apply hx; simp only [nextL]; rw [← h]; exact hm
        rw [← Function.update_of_ne this y G] at h; exact ⟨m, hm, h⟩
    simp only [tSimO, this]

lemma prob_and_false' {Ω : Type} [Fintype Ω] (A : Ω → Prop) (P : Ω → Prop) (h : ∀ ω, ¬ P ω) :
    prob (fun ω => A ω ∧ P ω) = 0 := by
  have : (fun ω => A ω ∧ P ω) = fun _ => False := by funext ω; simp [h ω]
  rw [this]; simp [prob]

lemma badT_bound [Fintype M] [DecidableEq M] [Fintype RC] [Nonempty RC] [DecidableEq CT]
    (E : PKE KC RC PK SK M CT) (kc : KC) (ms : M) (cs : CT) (δ s : ℝ)
    (hδ : ∀ m, prob (fun r : RC => failT E kc m r) ≤ δ)
    (hs : ∀ m c, prob (fun r : RC => E.enc (E.keygen kc).1 m r = c) ≤ s)
    (hδ0 : 0 ≤ δ) (hs0 : 0 ≤ s) (L : List M) (Aev : (M → RC) → Prop)
    (hA : ∀ G x y, x ∉ L → x ≠ ms → (Aev (Function.update G x y) ↔ Aev G))
    (q : OWQ M M CT) :
    prob (fun G => Aev G ∧ badT E kc ms cs G L q) ≤
      (if owIsV q then s else δ) * prob Aev := by
  have hfresh : ∀ (m : M) (P : RC → Prop),
      prob (fun G => Aev G ∧ (m ∉ L ∧ m ≠ ms ∧ P (G m))) ≤ prob P * prob Aev := by
    intro m P
    by_cases hm : m ∉ L ∧ m ≠ ms
    · have : (fun G => Aev G ∧ (m ∉ L ∧ m ≠ ms ∧ P (G m))) = fun G => Aev G ∧ P (G m) := by
        funext G; simp [hm.1, hm.2]
      rw [this, prob_indep m Aev (fun G y => hA G m y hm.1 hm.2) P, mul_comm]
    · rw [prob_and_false' _ _ (fun G h => hm ⟨h.1, h.2.1⟩)]
      exact mul_nonneg (prob_nonneg _) (prob_nonneg _)
  rcases q with m | ⟨m, c⟩ | c
  · simp only [badT, owIsV, Bool.false_eq_true, if_false]
    exact le_trans (hfresh m (failT E kc m))
      (mul_le_mul_of_nonneg_right (hδ m) (prob_nonneg _))
  · simp only [badT, owIsV, Bool.false_eq_true, if_false]
    exact le_trans (hfresh m (failT E kc m))
      (mul_le_mul_of_nonneg_right (hδ m) (prob_nonneg _))
  · simp only [badT, owIsV, if_true]
    by_cases hd : ∃ m', E.dec (E.keygen kc).2 c = some m'
    · obtain ⟨m', hd⟩ := hd
      apply le_trans (prob_mono (F := fun G => Aev G ∧
        (m' ∉ L ∧ m' ≠ ms ∧ E.enc (E.keygen kc).1 m' (G m') = c)) ?_)
      · exact le_trans (hfresh m' (fun r => E.enc (E.keygen kc).1 m' r = c))
          (mul_le_mul_of_nonneg_right (hs m' c) (prob_nonneg _))
      · rintro G ⟨hA', _, m'', h1, h2, h3, h4⟩
        rw [hd] at h1; cases h1; exact ⟨hA', h3, h4, h2⟩
    · rw [prob_and_false' _ _ (fun G h => by obtain ⟨_, m', h1, _⟩ := h; exact hd ⟨m', h1⟩)]
      exact mul_nonneg hs0 (prob_nonneg _)

end T

end CityFO

-- ===== TD =====

namespace CityFO

open Classical

section T
variable {KC RC PK SK M CT : Type}

theorem lazyT [Fintype M] [DecidableEq M] [Fintype RC] [Nonempty RC] [DecidableEq CT]
    (E : PKE KC RC PK SK M CT) (kc : KC) (ms : M) (cs : CT) (δ s : ℝ)
    (hδ : ∀ m, prob (fun r : RC => failT E kc m r) ≤ δ)
    (hs : ∀ m c, prob (fun r : RC => E.enc (E.keygen kc).1 m r = c) ≤ s)
    (hδ0 : 0 ≤ δ) (hs0 : 0 ≤ s) (c : OComp (OWQ M M CT) (OWR RC) M) :
    ∀ (L : List M) (a b v : ℕ) (Aev : (M → RC) → Prop),
      c.Bounded owIsG a → c.Bounded owIsP b → c.Bounded owIsV v →
      (∀ G x y, x ∉ L → x ≠ ms → (Aev (Function.update G x y) ↔ Aev G)) →
      prob (fun G => Aev G ∧ BadRun (tSimO E G (E.keygen kc).1 cs) (badT E kc ms cs G) c L) ≤
        (((a : ℝ) + b) * δ + v * s) * prob Aev := by
  induction c with
  | ret x =>
    intro L a b v Aev _ _ _ _
    rw [prob_and_false' _ _ (fun G h => by simp [BadRun] at h)]
    exact mul_nonneg (by positivity) (prob_nonneg _)
  | query q k ih =>
    intro L a b v Aev hG hP hV hA
    simp only [BadRun, tSim_snd]
    set L' := nextL L q with hL'
    have hstep : ∀ a' b' v' : ℕ, (∀ r, (k r).Bounded owIsG a') → (∀ r, (k r).Bounded owIsP b') →
        (∀ r, (k r).Bounded owIsV v') →
        prob (fun G => Aev G ∧ BadRun (tSimO E G (E.keygen kc).1 cs) (badT E kc ms cs G)
          (k (tSimO E G (E.keygen kc).1 cs L q).1) L') ≤
          (((a' : ℝ) + b') * δ + v' * s) * prob Aev := by
      intro a' b' v' hG' hP' hV'
      rw [prob_sum_cases (fun G => (tSimO E G (E.keygen kc).1 cs L q).1)
        (fun G r => Aev G ∧ BadRun (tSimO E G (E.keygen kc).1 cs) (badT E kc ms cs G) (k r) L')]
      rw [prob_sum_cases' (fun G => (tSimO E G (E.keygen kc).1 cs L q).1) Aev, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      have := ih r L' a' b' v' (fun G => Aev G ∧ (tSimO E G (E.keygen kc).1 cs L q).1 = r)
        (hG' r) (hP' r) (hV' r) (by
          intro G x y hx hxm
          have hxL : x ∉ L := fun h => hx (subset_nextL L q x h)
          rw [hA G x y hxL hxm, tSim_fst_update E G _ cs L q x y hx])
      refine le_trans (le_of_eq ?_) this
      apply prob_congr; intro G; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
      · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩
    have hbad := badT_bound E kc ms cs δ s hδ hs hδ0 hs0 L Aev hA q
    have hsplit : prob (fun G => Aev G ∧ (badT E kc ms cs G L q ∨
        BadRun (tSimO E G (E.keygen kc).1 cs) (badT E kc ms cs G)
          (k (tSimO E G (E.keygen kc).1 cs L q).1) L')) ≤
        prob (fun G => Aev G ∧ badT E kc ms cs G L q) +
        prob (fun G => Aev G ∧ BadRun (tSimO E G (E.keygen kc).1 cs) (badT E kc ms cs G)
          (k (tSimO E G (E.keygen kc).1 cs L q).1) L') := by
      refine le_trans (prob_mono ?_) (prob_or_le _ _)
      rintro G ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    refine le_trans hsplit ?_
    have hPA := prob_nonneg Aev
    rcases q with m | ⟨m, c⟩ | c
    · simp only [OComp.Bounded, owIsG, owIsP, owIsV, if_true, Bool.false_eq_true,
        if_false] at hG hP hV hbad
      have h2 := hstep (a - 1) b v hG.2 hP hV
      have ha : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [ha] at h2
      nlinarith
    · simp only [OComp.Bounded, owIsG, owIsP, owIsV, if_true, Bool.false_eq_true,
        if_false] at hG hP hV hbad
      have h2 := hstep a (b - 1) v hG hP.2 hV
      have hb : ((b - 1 : ℕ) : ℝ) = b - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hb] at h2
      nlinarith
    · simp only [OComp.Bounded, owIsG, owIsP, owIsV, if_true, Bool.false_eq_true,
        if_false] at hG hP hV hbad
      have h2 := hstep a b (v - 1) hG hP hV.2
      have hv : ((v - 1 : ℕ) : ℝ) = v - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hv] at h2
      nlinarith

end T

end CityFO

-- ===== TE =====

namespace CityFO

open Classical

section T
variable {KC RC PK SK M CT : Type}

lemma sim_mono [DecidableEq CT] (E : PKE KC RC PK SK M CT) (g : M → RC) (pk : PK) (cs : CT)
    (c : OComp (OWQ M M CT) (OWR RC) M) (L : List M) :
    ∀ x ∈ L, x ∈ (c.run (tSimO E g pk cs) L).2 := by
  induction c generalizing L with
  | ret a => intro x hx; exact hx
  | query q k ih =>
    intro x hx
    simp only [OComp.run]
    apply ih
    rw [tSim_snd]; exact subset_nextL L q x hx

lemma sim_len [DecidableEq CT] (E : PKE KC RC PK SK M CT) (g : M → RC) (pk : PK) (cs : CT)
    (c : OComp (OWQ M M CT) (OWR RC) M) (L : List M) (a b : ℕ)
    (ha : c.Bounded owIsG a) (hb : c.Bounded owIsP b) :
    (c.run (tSimO E g pk cs) L).2.length ≤ L.length + a + b := by
  induction c generalizing L a b with
  | ret x => simp only [OComp.run]; omega
  | query q k ih =>
    simp only [OComp.run]
    rcases q with m | ⟨m, c⟩ | c
    · simp only [OComp.Bounded, owIsG, owIsP, if_true, Bool.false_eq_true, if_false] at ha hb
      have := ih (.inl (g m)) (L ++ [m]) (a - 1) b (ha.2 _) (hb _)
      simp only [tSimO, List.length_append, List.length_singleton] at this ⊢
      omega
    · simp only [OComp.Bounded, owIsG, owIsP, if_true, Bool.false_eq_true, if_false] at ha hb
      have := ih (.inr (decide (E.enc pk m (g m) = c))) (L ++ [m]) a (b - 1) (ha _) (hb.2 _)
      simp only [tSimO, List.length_append, List.length_singleton] at this ⊢
      omega
    · simp only [OComp.Bounded, owIsG, owIsP, Bool.false_eq_true, if_false] at ha hb
      exact ih _ L a b (ha _) (hb _)

lemma tSim_congr [DecidableEq CT] (E : PKE KC RC PK SK M CT) (G g : M → RC) (pk : PK) (cs : CT)
    (L : List M) (q : OWQ M M CT) (h : ∀ x ∈ nextL L q, G x = g x) :
    tSimO E G pk cs L q = tSimO E g pk cs L q := by
  rcases q with m | ⟨m, c⟩ | c
  · simp [tSimO, h m (by simp [nextL])]
  · simp [tSimO, h m (by simp [nextL])]
  · have : L.any (fun m => decide (E.enc pk m (G m) = c)) =
        L.any (fun m => decide (E.enc pk m (g m) = c)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm, h'⟩; rw [h m (by simpa [nextL] using hm)] at h'; exact ⟨m, hm, h'⟩
      · rintro ⟨m, hm, h'⟩; rw [← h m (by simpa [nextL] using hm)] at h'; exact ⟨m, hm, h'⟩
    simp only [tSimO, this]

lemma sim_swap [DecidableEq M] [DecidableEq CT] (E : PKE KC RC PK SK M CT) (G g : M → RC)
    (pk : PK) (cs : CT) (ms : M) (hG : ∀ x, x ≠ ms → G x = g x)
    (c : OComp (OWQ M M CT) (OWR RC) M) (L : List M) :
    (ms ∈ (c.run (tSimO E G pk cs) L).2 ++ [(c.run (tSimO E G pk cs) L).1]) ↔
      (ms ∈ (c.run (tSimO E g pk cs) L).2 ++ [(c.run (tSimO E g pk cs) L).1]) := by
  induction c generalizing L with
  | ret a => rfl
  | query q k ih =>
    simp only [OComp.run]
    by_cases hm : ms ∈ nextL L q
    · have h1 := sim_mono E G pk cs (k (tSimO E G pk cs L q).1) (tSimO E G pk cs L q).2 ms
        (by rw [tSim_snd]; exact hm)
      have h2 := sim_mono E g pk cs (k (tSimO E g pk cs L q).1) (tSimO E g pk cs L q).2 ms
        (by rw [tSim_snd]; exact hm)
      simp [h1, h2]
    · rw [tSim_congr E G g pk cs L q (fun x hx => hG x (fun h => hm (h ▸ hx)))]
      exact ih _ _

/-- Guessing the index: `redT` wins with probability at least `Pr[m* ∈ L ++ [out]] / (n+1)`. -/
lemma redT_bound [Fintype KC] [Fintype RC] [Nonempty RC] [Fintype M] [DecidableEq M]
    [DecidableEq CT] (E : PKE KC RC PK SK M CT) (n : ℕ)
    (A : OAdv (PK × CT) (OWQ M M CT) (OWR RC) M)
    (hlen : ∀ ω i g, ((A.comp ω i).run (tSimO E g i.1 i.2) []).2.length ≤ n) :
    prob (fun w : A.Ω × (M → RC) × KC × M × RC =>
      w.2.2.2.1 ∈ ((A.comp w.1 ((E.keygen w.2.2.1).1, E.enc (E.keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)).run
          (tSimO E w.2.1 (E.keygen w.2.2.1).1 (E.enc (E.keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)) []).2 ++
        [((A.comp w.1 ((E.keygen w.2.2.1).1, E.enc (E.keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)).run
          (tSimO E w.2.1 (E.keygen w.2.2.1).1 (E.enc (E.keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)) []).1])
      ≤ (n + 1 : ℝ) * advOWCPA E (redT E n A) := by
  unfold advOWCPA
  let e : (A.Ω × (M → RC) × KC × M × RC) × Fin (n + 1) ≃ (redT E n A).Ω × KC × M × RC :=
    { toFun := fun x => ((x.1.1, x.1.2.1, x.2), x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2)
      invFun := fun u => ((u.1.1, u.1.2.1, u.2.1, u.2.2.1, u.2.2.2), u.1.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  conv_rhs => rw [← prob_equiv e, prob_prod]
  conv_lhs => rw [prob_eq_sum]
  rw [mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  rintro ⟨ω, g, kc, m, r⟩ _
  by_cases hE : m ∈ ((A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 m r)).run
          (tSimO E g (E.keygen kc).1 (E.enc (E.keygen kc).1 m r)) []).2 ++
        [((A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 m r)).run
          (tSimO E g (E.keygen kc).1 (E.enc (E.keygen kc).1 m r)) []).1]
  · rw [ind_of hE]
    set l := ((A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 m r)).run
          (tSimO E g (E.keygen kc).1 (E.enc (E.keygen kc).1 m r)) []).2 ++
        [((A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 m r)).run
          (tSimO E g (E.keygen kc).1 (E.enc (E.keygen kc).1 m r)) []).1] with hl
    have hlen' : l.length ≤ n + 1 := by
      rw [hl, List.length_append, List.length_singleton]
      have := hlen ω ((E.keygen kc).1, E.enc (E.keygen kc).1 m r) g
      simp only at this
      omega
    obtain ⟨i, hi, hmi⟩ := List.mem_iff_getElem.mp hE
    let i0 : Fin (n + 1) := ⟨i, by omega⟩
    have hge : prob (fun j : Fin (n + 1) => j = i0) ≤
        prob (fun j : Fin (n + 1) => (redT E n A).run (e ((ω, g, kc, m, r), j)).1
          ((E.keygen (e ((ω, g, kc, m, r), j)).2.1).1,
            E.enc (E.keygen (e ((ω, g, kc, m, r), j)).2.1).1 (e ((ω, g, kc, m, r), j)).2.2.1
              (e ((ω, g, kc, m, r), j)).2.2.2) = (e ((ω, g, kc, m, r), j)).2.2.1) := by
      apply prob_mono
      intro j hj
      subst hj
      show ((l[i]?).getD _) = m
      rw [List.getElem?_eq_getElem hi]
      exact hmi
    have h1 : prob (fun j : Fin (n + 1) => j = i0) = 1 / (n + 1 : ℝ) := by
      unfold prob
      have hc : ∀ inst : DecidablePred (fun j : Fin (n + 1) => j = i0),
          (@Finset.filter _ (fun j => j = i0) inst Finset.univ).card = 1 := by
        intro inst; rw [Finset.card_eq_one]; exact ⟨i0, by ext; simp⟩
      rw [hc]
      simp
    rw [h1] at hge
    have : (n + 1 : ℝ) * (1 / (n + 1)) = 1 := by field_simp
    nlinarith
  · rw [ind_of_not hE]
    exact mul_nonneg (by positivity) (prob_nonneg _)

end T

end CityFO

-- ===== TF =====

namespace CityFO

open Classical

section T
variable {KC RC PK SK M CT : Type}

/-- Game 1 event: `m*` is among the messages queried (to `G`/PCO) or output, in the
simulated world with challenge `Enc(pk, m*; G m*)`. -/
def simE1 [DecidableEq CT] (E : PKE KC RC PK SK M CT) (A : OAdv (PK × CT) (OWQ M M CT) (OWR RC) M)
    (ω : A.Ω) (G : M → RC) (kc : KC) (ms : M) : Prop :=
  ms ∈ ((A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms (G ms))).run
      (tSimO E G (E.keygen kc).1 (E.enc (E.keygen kc).1 ms (G ms))) []).2 ++
    [((A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms (G ms))).run
      (tSimO E G (E.keygen kc).1 (E.enc (E.keygen kc).1 ms (G ms))) []).1]

lemma BR_bound [Fintype M] [DecidableEq M] [Fintype RC] [Nonempty RC] [DecidableEq CT]
    (E : PKE KC RC PK SK M CT) (kc : KC) (ms : M) (δ s : ℝ)
    (hδ : ∀ m, prob (fun r : RC => failT E kc m r) ≤ δ)
    (hs : ∀ m c, prob (fun r : RC => E.enc (E.keygen kc).1 m r = c) ≤ s)
    (hδ0 : 0 ≤ δ) (hs0 : 0 ≤ s) (qG qP qV : ℕ) (A : OAdv (PK × CT) (OWQ M M CT) (OWR RC) M)
    (hG : A.Bounded owIsG qG) (hP : A.Bounded owIsP qP) (hV : A.Bounded owIsV qV) (ω : A.Ω) :
    prob (fun G : M → RC => BadRun (tSimO E G (E.keygen kc).1 (E.enc (E.keygen kc).1 ms (G ms)))
      (badT E kc ms (E.enc (E.keygen kc).1 ms (G ms)) G)
      (A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms (G ms))) []) ≤
      ((qG : ℝ) + qP) * δ + qV * s := by
  rw [prob_sum_cases (fun G : M → RC => G ms) (fun G v =>
    BadRun (tSimO E G (E.keygen kc).1 (E.enc (E.keygen kc).1 ms v))
      (badT E kc ms (E.enc (E.keygen kc).1 ms v) G)
      (A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms v)) [])]
  have h1 : prob (fun _ : M → RC => True) = 1 := by rw [prob_const]; exact ind_of trivial
  have h2 := prob_sum_cases' (fun G : M → RC => G ms) (fun _ => True)
  calc ∑ v, prob (fun G : M → RC => G ms = v ∧
          BadRun (tSimO E G (E.keygen kc).1 (E.enc (E.keygen kc).1 ms v))
            (badT E kc ms (E.enc (E.keygen kc).1 ms v) G)
            (A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms v)) [])
      ≤ ∑ v, (((qG : ℝ) + qP) * δ + qV * s) * prob (fun G : M → RC => True ∧ G ms = v) := by
        apply Finset.sum_le_sum
        intro v _
        have := lazyT E kc ms (E.enc (E.keygen kc).1 ms v) δ s hδ hs hδ0 hs0
          (A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms v)) [] qG qP qV
          (fun G => G ms = v) (hG _ _) (hP _ _) (hV _ _)
          (fun G x y _ hx => by simp [Function.update_of_ne (Ne.symm hx)])
        refine le_trans this (le_of_eq ?_)
        congr 1; apply prob_congr; intro G; simp
    _ = ((qG : ℝ) + qP) * δ + qV * s := by rw [← Finset.mul_sum, ← h2, h1, mul_one]

lemma fiber_T [Fintype M] [DecidableEq M] [Fintype RC] [Nonempty RC] [DecidableEq CT]
    (E : PKE KC RC PK SK M CT) (kc : KC) (ms : M) (δ s : ℝ)
    (hδ : ∀ m, prob (fun r : RC => failT E kc m r) ≤ δ)
    (hs : ∀ m c, prob (fun r : RC => E.enc (E.keygen kc).1 m r = c) ≤ s)
    (hδ0 : 0 ≤ δ) (hs0 : 0 ≤ s) (qG qP qV : ℕ) (A : OAdv (PK × CT) (OWQ M M CT) (OWR RC) M)
    (hG : A.Bounded owIsG qG) (hP : A.Bounded owIsP qP) (hV : A.Bounded owIsV qV) (ω : A.Ω) :
    prob (fun G : M → RC => owOut (TF E) A (ω, G, kc, ms, ()) = ms) ≤
      prob (fun G => simE1 E A ω G kc ms) + prob (fun r : RC => failT E kc ms r) +
        (((qG : ℝ) + qP) * δ + qV * s) := by
  have hpt : ∀ G : M → RC, owOut (TF E) A (ω, G, kc, ms, ()) = ms →
      (simE1 E A ω G kc ms ∨ failT E kc ms (G ms)) ∨
        BadRun (tSimO E G (E.keygen kc).1 (E.enc (E.keygen kc).1 ms (G ms)))
          (badT E kc ms (E.enc (E.keygen kc).1 ms (G ms)) G)
          (A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms (G ms))) [] := by
    intro G hwin
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨⟨hE1, hfm⟩, hBR⟩ := hcon
    have hrun := run_congr _ (realTr E kc (E.enc (E.keygen kc).1 ms (G ms)) G) _
      (fun L => ∀ m ∈ L, ¬ failT E kc m (G m))
      (fun L q hL hb => by
        obtain ⟨h1, h2⟩ := sim_real_agree E kc ms G hfm L hL q hb
        exact ⟨h1, by rw [tSim_snd]; exact h2⟩)
      _ [] (by simp) hBR
    have heval := OComp.run_fst_eq_eval
      (owO (TF E) G ((TF E G).keygen kc).2 (E.enc (E.keygen kc).1 ms (G ms))) nextL
      (A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms (G ms))) []
    have hw : owOut (TF E) A (ω, G, kc, ms, ()) =
        ((A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms (G ms))).run
          (realTr E kc (E.enc (E.keygen kc).1 ms (G ms)) G) []).1 := heval.symm
    rw [hw, ← hrun] at hwin
    apply hE1
    unfold simE1
    rw [hwin]; simp
  have hfm : prob (fun G : M → RC => failT E kc ms (G ms)) =
      prob (fun r : RC => failT E kc ms r) := prob_eval_pt ms (failT E kc ms)
  calc prob (fun G : M → RC => owOut (TF E) A (ω, G, kc, ms, ()) = ms)
      ≤ prob (fun G : M → RC => (simE1 E A ω G kc ms ∨ failT E kc ms (G ms)) ∨
        BadRun (tSimO E G (E.keygen kc).1 (E.enc (E.keygen kc).1 ms (G ms)))
          (badT E kc ms (E.enc (E.keygen kc).1 ms (G ms)) G)
          (A.comp ω ((E.keygen kc).1, E.enc (E.keygen kc).1 ms (G ms))) []) := prob_mono hpt
    _ ≤ _ := prob_or_le _ _
    _ ≤ _ := by
      have := prob_or_le (fun G : M → RC => simE1 E A ω G kc ms)
        (fun G : M → RC => failT E kc ms (G ms))
      have := BR_bound E kc ms δ s hδ hs hδ0 hs0 qG qP qV A hG hP hV ω
      linarith

end T

end CityFO

-- ===== TG =====

namespace CityFO

open Classical

lemma prob_marg_left2 {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun x : α × β => E x.1) = prob E := by
  rw [← prob_equiv (Equiv.prodComm β α)]
  simp only [Equiv.prodComm_apply, Prod.fst_swap]
  exact prob_marg_right E

section T
variable {KC RC PK SK M CT : Type}

lemma couple_E1 [Fintype KC] [Fintype M] [DecidableEq M] [Fintype RC] [Nonempty RC]
    [DecidableEq CT] (E : PKE KC RC PK SK M CT) (A : OAdv (PK × CT) (OWQ M M CT) (OWR RC) M) :
    prob (fun w : A.Ω × (M → RC) × KC × M => simE1 E A w.1 w.2.1 w.2.2.1 w.2.2.2) =
    prob (fun w : A.Ω × (M → RC) × KC × M × RC =>
      w.2.2.2.1 ∈ ((A.comp w.1 ((E.keygen w.2.2.1).1, E.enc (E.keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)).run
          (tSimO E w.2.1 (E.keygen w.2.2.1).1 (E.enc (E.keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)) []).2 ++
        [((A.comp w.1 ((E.keygen w.2.2.1).1, E.enc (E.keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)).run
          (tSimO E w.2.1 (E.keygen w.2.2.1).1 (E.enc (E.keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)) []).1]) := by
  let e : A.Ω × (M → RC) × KC × M × RC ≃ (A.Ω × (M → RC) × KC × M) × RC :=
    { toFun := fun w => ((w.1, Function.update w.2.1 w.2.2.2.1 w.2.2.2.2, w.2.2.1, w.2.2.2.1),
        w.2.1 w.2.2.2.1)
      invFun := fun x => (x.1.1, Function.update x.1.2.1 x.1.2.2.2 x.2, x.1.2.2.1, x.1.2.2.2,
        x.1.2.1 x.1.2.2.2)
      left_inv := fun w => by simp
      right_inv := fun x => by simp }
  rw [← prob_marg_left2 (β := RC), ← prob_equiv e]
  apply prob_congr
  rintro ⟨ω, g, kc, m, r⟩
  simp only [e, Equiv.coe_fn_mk, simE1, Function.update_self]
  exact sim_swap E (Function.update g m r) g _ _ m (fun x hx => Function.update_of_ne hx r g) _ []

lemma avg_delta [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M] (Ω : Type) [Fintype Ω]
    (E : PKE KC RC PK SK M CT) :
    (∑ a : Ω × KC × M × Unit,
      ((Finset.univ.sup (failCnt E a.2.1) : ℕ) : ℝ) / Fintype.card RC) /
        Fintype.card (Ω × KC × M × Unit) ≤ corrErr E := by
  rcases Nat.eq_zero_or_pos (Fintype.card (Ω × KC × M × Unit)) with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; exact corrErr_nonneg E
  have hΩ : 0 < Fintype.card Ω := by simp [Fintype.card_prod] at h0; exact h0.1
  have hK : 0 < Fintype.card KC := by simp [Fintype.card_prod] at h0; exact h0.2.1
  have hM : 0 < Fintype.card M := by simp [Fintype.card_prod] at h0; exact h0.2.2
  apply le_of_eq
  unfold corrErr
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_unit, Nat.cast_mul, Nat.cast_one, mul_one]
  push_cast
  have : (0:ℝ) < Fintype.card Ω := by exact_mod_cast hΩ
  have : (0:ℝ) < Fintype.card KC := by exact_mod_cast hK
  have : (0:ℝ) < Fintype.card M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos (Fintype.card RC) with hR | hR
  · simp [hR]
  have : (0:ℝ) < Fintype.card RC := by exact_mod_cast hR
  simp_rw [mul_div_assoc', ← Finset.sum_div, ← Finset.mul_sum]
  field_simp

theorem T_owpcva' {KC RC PK SK M CT : Type} [Fintype KC] [Fintype RC] [Nonempty RC] [Fintype M]
    [DecidableEq M] [DecidableEq CT] (E : PKE KC RC PK SK M CT) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : E.Spread s)
    (qG qP qV : ℕ) (A : OAdv (PK × CT) (OWQ M M CT) (OWR RC) M)
    (hG : A.Bounded owIsG qG) (hP : A.Bounded owIsP qP) (hV : A.Bounded owIsV qV) :
    advOW (TF E) A ≤
      (qG + qP + 1 : ℝ) * corrErr E + qV * s +
        (qG + qP + 1 : ℝ) * advOWCPA E (redT E (qG + qP) A) := by
  let δk : KC → ℝ := fun kc => ((Finset.univ.sup (failCnt E kc) : ℕ) : ℝ) / Fintype.card RC
  have hRC : (0 : ℝ) < Fintype.card RC := by exact_mod_cast Fintype.card_pos
  have hδ : ∀ kc m, prob (fun r : RC => failT E kc m r) ≤ δk kc := by
    intro kc m
    have := prob_fail_eq E kc m
    unfold failT
    rw [this]
    apply div_le_div_of_nonneg_right _ hRC.le
    exact_mod_cast Finset.le_sup (f := failCnt E kc) (Finset.mem_univ m)
  have hδ0 : ∀ kc, 0 ≤ δk kc := fun kc => by positivity
  have hsp : ∀ kc m c, prob (fun r : RC => E.enc (E.keygen kc).1 m r = c) ≤ s := hs
  -- per-fibre bound
  have hfib : ∀ a : A.Ω × KC × M × Unit,
      prob (fun G : M → RC => owOut (TF E) A (a.1, G, a.2.1, a.2.2.1, a.2.2.2) = a.2.2.1) ≤
        prob (fun G => simE1 E A a.1 G a.2.1 a.2.2.1) + δk a.2.1 +
          (((qG : ℝ) + qP) * δk a.2.1 + qV * s) := by
    rintro ⟨ω, kc, ms, u⟩
    have := fiber_T E kc ms (δk kc) s (hδ kc) (hsp kc) (hδ0 kc) hs0 qG qP qV A hG hP hV ω
    have h2 := hδ kc ms
    exact le_trans this (by linarith)
  -- Game 1 → redT
  have hE1 : prob (fun x : (A.Ω × KC × M × Unit) × (M → RC) =>
      simE1 E A x.1.1 x.2 x.1.2.1 x.1.2.2.1) ≤
      ((qG + qP : ℕ) + 1 : ℝ) * advOWCPA E (redT E (qG + qP) A) := by
    let e : (A.Ω × KC × M × Unit) × (M → RC) ≃ A.Ω × (M → RC) × KC × M :=
      { toFun := fun x => (x.1.1, x.2, x.1.2.1, x.1.2.2.1)
        invFun := fun w => ((w.1, w.2.2.1, w.2.2.2, ()), w.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := prob_equiv e (fun w : A.Ω × (M → RC) × KC × M => simE1 E A w.1 w.2.1 w.2.2.1 w.2.2.2)
    rw [show (fun x : (A.Ω × KC × M × Unit) × (M → RC) => simE1 E A x.1.1 x.2 x.1.2.1 x.1.2.2.1) =
      (fun x => simE1 E A (e x).1 (e x).2.1 (e x).2.2.1 (e x).2.2.2) from rfl, h1, couple_E1]
    apply redT_bound
    intro ω i g
    have := sim_len E g i.1 i.2 (A.comp ω i) [] qG qP (hG ω i) (hP ω i)
    simpa using this
  -- assemble
  unfold advOW
  let e2 : (A.Ω × KC × M × Unit) × (M → RC) ≃ A.Ω × (M → RC) × KC × M × Unit :=
    { toFun := fun x => (x.1.1, x.2, x.1.2.1, x.1.2.2.1, x.1.2.2.2)
      invFun := fun w => ((w.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2), w.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← prob_equiv e2, prob_prod]
  have hsum : (∑ a : A.Ω × KC × M × Unit,
      prob (fun G : M → RC => owOut (TF E) A (e2 (a, G)) = (e2 (a, G)).2.2.2.1)) ≤
      ∑ a : A.Ω × KC × M × Unit, (prob (fun G => simE1 E A a.1 G a.2.1 a.2.2.1) +
        (((qG : ℝ) + qP + 1) * δk a.2.1 + qV * s)) := by
    apply Finset.sum_le_sum; intro a _
    have := hfib a
    simp only [e2, Equiv.coe_fn_mk]
    linarith
  have hcard : (0 : ℝ) ≤ Fintype.card (A.Ω × KC × M × Unit) := Nat.cast_nonneg _
  refine le_trans (div_le_div_of_nonneg_right hsum hcard) ?_
  rw [Finset.sum_add_distrib, add_div, Finset.sum_add_distrib, add_div]
  have hA1 : (∑ a : A.Ω × KC × M × Unit, prob (fun G => simE1 E A a.1 G a.2.1 a.2.2.1)) /
      Fintype.card (A.Ω × KC × M × Unit) ≤
      ((qG + qP : ℕ) + 1 : ℝ) * advOWCPA E (redT E (qG + qP) A) := by
    rw [← prob_prod (fun x : (A.Ω × KC × M × Unit) × (M → RC) =>
      simE1 E A x.1.1 x.2 x.1.2.1 x.1.2.2.1)]
    exact hE1
  have hA2 : (∑ a : A.Ω × KC × M × Unit, ((qG : ℝ) + qP + 1) * δk a.2.1) /
      Fintype.card (A.Ω × KC × M × Unit) ≤ ((qG : ℝ) + qP + 1) * corrErr E := by
    rw [← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (avg_delta A.Ω E) (by positivity)
  have hA3 : (∑ _a : A.Ω × KC × M × Unit, (qV : ℝ) * s) /
      Fintype.card (A.Ω × KC × M × Unit) ≤ qV * s :=
    avg_le _ _ (by positivity) (fun _ => le_rfl)
  push_cast at hA1
  linarith

end T

end CityFO

-- ===== Easy =====

namespace CityFO

open Classical

theorem until_bad' {Q R W : Type} [Fintype W] (c : W → OComp Q R Bool) (O₁ O₂ : W → Q → R)
    (bad : W → Q → Prop) (h : ∀ w q, ¬ bad w q → O₁ w q = O₂ w q) :
    |prob (fun w => (c w).eval (O₁ w) = true) - prob (fun w => (c w).eval (O₂ w) = true)| ≤
      prob (fun w => ∃ q ∈ (c w).queries (O₁ w), bad w q) := by
  apply abs_prob_sub_le
  intro w hw
  push Not at hw
  rw [(OComp.eval_congr_noBad (O₁ w) (O₂ w) (bad w) (h w) (c w) hw).1]

lemma prob_mem_finset {M : Type} [Fintype M] (S : Finset M) :
    prob (fun s : M => s ∈ S) = (S.card : ℝ) / Fintype.card M := by
  unfold prob; congr 2; congr 1; ext; simp

theorem guess_gen {I Q R α W M : Type} [Fintype W] [Fintype M] (A : OAdv I Q R α)
    (inp : W → I) (O : W → Q → R) (f : Q → M) (p : Q → Bool) (q : ℕ) (hA : A.Bounded p q) :
    prob (fun x : A.Ω × W × M =>
      ∃ y ∈ (A.comp x.1 (inp x.2.1)).queries (O x.2.1), p y = true ∧ f y = x.2.2) ≤
      (q : ℝ) / Fintype.card M := by
  let e : (A.Ω × W) × M ≃ A.Ω × W × M := Equiv.prodAssoc _ _ _
  rw [← prob_equiv e]
  apply prob_prod_le _ _ (by positivity)
  intro a
  let L := (A.comp a.1 (inp a.2)).queries (O a.2)
  have hsub : ∀ s : M, (∃ y ∈ L, p y = true ∧ f y = s) ↔ s ∈ ((L.filter p).map f).toFinset := by
    intro s; simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨y, hy, hp, hf⟩; exact ⟨y, ⟨hy, hp⟩, hf⟩
    · rintro ⟨y, ⟨hy, hp⟩, hf⟩; exact ⟨y, hy, hp, hf⟩
  calc prob (fun b : M => ∃ y ∈ (A.comp (e (a, b)).1 (inp (e (a, b)).2.1)).queries
          (O (e (a, b)).2.1), p y = true ∧ f y = (e (a, b)).2.2)
      = prob (fun s : M => s ∈ ((L.filter p).map f).toFinset) := prob_congr fun s => hsub s
    _ = (((L.filter p).map f).toFinset.card : ℝ) / Fintype.card M := prob_mem_finset _
    _ ≤ (q : ℝ) / Fintype.card M := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have h1 := List.toFinset_card_le ((L.filter p).map f)
      have h2 : (L.filter p).length ≤ q := by
        rw [← List.countP_eq_length_filter]
        exact OComp.countP_queries_le _ _ (hA a.1 (inp a.2))
      simp at h1
      exact_mod_cast le_trans h1 h2

theorem query_guess' {I Q R α W M : Type} [Fintype W] [Fintype M] (A : OAdv I Q R α)
    (inp : W → I) (O : W → Q → R) (f : Q → M) (q : ℕ) (hA : A.Bounded (fun _ => true) q) :
    prob (fun x : A.Ω × W × M =>
      ∃ y ∈ (A.comp x.1 (inp x.2.1)).queries (O x.2.1), f y = x.2.2) ≤
      (q : ℝ) / Fintype.card M := by
  have := guess_gen A inp O f (fun _ => true) q hA
  simpa using this

end CityFO

-- ===== UA =====

namespace CityFO

open Classical

section StepA
variable {KC RC PK SK M CT K X Y : Type}

/-- Step A: the real-key and random-key worlds differ only once `H(m*, c*)` is queried. -/
theorem stepA [DecidableEq X] [Fintype X] [Fintype Y] [DecidableEq M] [Fintype M]
    [DecidableEq CT] [Fintype CT] [Fintype K] [Nonempty K] [Fintype KC] [Fintype RC]
    (Kf : (X → Y) → (M × CT → K) → KEM KC (M × RC) PK SK K CT)
    (hkey : ∀ g h h', (Kf g h).keygen = (Kf g h').keygen)
    (henc1 : ∀ g h h' pk mr, ((Kf g h).encap pk mr).1 = ((Kf g h').encap pk mr).1)
    (henc2 : ∀ g h pk mr, ((Kf g h).encap pk mr).2 = h (mr.1, ((Kf g h).encap pk mr).1))
    (hdec : ∀ g h h' sk c, (∀ m, h (m, c) = h' (m, c)) → (Kf g h).decap sk c = (Kf g h').decap sk c)
    (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool) :
    advCCA Kf B ≤ prob (fun w : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K =>
      ∃ q ∈ (B.comp w.1 (((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1,
          ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).1,
          w.2.2.2.2.2)).queries
        (kemO Kf w.2.1 w.2.2.1 ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).2
          ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).1),
        q = .inr (.inl (w.2.2.2.2.1.1,
          ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).1))) := by
  let W := B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K
  let h0 : M × CT → K := fun _ => Classical.arbitrary K
  let pt : W → M × CT := fun w =>
    (w.2.2.2.2.1.1, ((Kf w.2.1 h0).encap ((Kf w.2.1 h0).keygen w.2.2.2.1).1 w.2.2.2.2.1).1)
  have hpt : ∀ w : W, ∀ h, pt w = (w.2.2.2.2.1.1,
      ((Kf w.2.1 h).encap ((Kf w.2.1 h).keygen w.2.2.2.1).1 w.2.2.2.2.1).1) := by
    intro w h
    simp only [pt]
    rw [hkey w.2.1 h0 h, henc1 w.2.1 h0 h]
  let φ : W → W := fun w =>
    (w.1, w.2.1, Function.update w.2.2.1 (pt w) w.2.2.2.2.2, w.2.2.2.1, w.2.2.2.2.1,
      w.2.2.1 (pt w))
  have hφ : Function.Involutive φ := by
    intro w
    simp only [φ, pt]
    ext <;> simp
  let e : W ≃ W := hφ.toPerm
  unfold advCCA
  have hP0 : prob (fun w : W => kemOut Kf B false w = true) =
      prob (fun w : W => kemOut Kf B false (φ w) = true) :=
    (prob_equiv e (fun w => kemOut Kf B false w = true)).symm
  rw [hP0]
  apply abs_prob_sub_le
  intro w hw
  push Not at hw
  obtain ⟨ω, g, h, kc, mr, k⟩ := w
  have hp := hpt (ω, g, h, kc, mr, k) h
  simp only at hp hw
  set p := pt (ω, g, h, kc, mr, k) with hpdef
  have hkey' : (Kf g (Function.update h p k)).keygen kc = (Kf g h).keygen kc := by rw [hkey]
  have hcs : ((Kf g (Function.update h p k)).encap ((Kf g h).keygen kc).1 mr).1 =
      ((Kf g h).encap ((Kf g h).keygen kc).1 mr).1 := henc1 _ _ _ _ _
  have hk0 : ((Kf g (Function.update h p k)).encap ((Kf g h).keygen kc).1 mr).2 = k := by
    rw [henc2, hcs, ← hp]; simp
  simp only [kemOut, φ, ← hpdef, hkey', Bool.false_eq_true, if_false, if_true]
  rw [hcs, hk0]
  set pk := ((Kf g h).keygen kc).1
  set cs := ((Kf g h).encap pk mr).1
  have := OComp.eval_congr_noBad (kemO Kf g h ((Kf g h).keygen kc).2 cs)
    (kemO Kf g (Function.update h p k) ((Kf g h).keygen kc).2 cs)
    (fun q => q = .inr (.inl p)) ?_ (B.comp ω (pk, cs, k)) ?_
  · rw [this.1]
  · intro q hq
    rcases q with x | z | c
    · rfl
    · simp only [kemO]
      have : z ≠ p := fun h' => hq (by rw [h'])
      rw [Function.update_of_ne this]
    · simp only [kemO]
      split_ifs with hc
      · rfl
      · congr 2
        apply hdec
        intro m
        have : (m, c) ≠ p := by
          intro h'; apply hc; rw [hp] at h'; exact (Prod.mk.inj h').2
        rw [Function.update_of_ne this]
  · intro q hq h'
    exact hw q hq (by rw [h', hp])

end StepA

end CityFO

-- ===== UB =====

namespace CityFO

open Classical

lemma prob_marg_left {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun x : α × β => E x.1) = prob E := by
  rw [← prob_equiv (Equiv.prodComm β α)]
  simp only [Equiv.prodComm_apply, Prod.fst_swap]
  exact prob_marg_right E

section U
variable {KC RC PK SK M CT K X Y : Type}

/-- The coupling of `redU`'s coins `(h', d)` with a random oracle `H`. -/
def swapHD [DecidableEq M] (u : CT → Option M) (hd : (M × CT → K) × (CT → K)) :
    (M × CT → K) × (CT → K) :=
  (fun mc => if u mc.2 = some mc.1 then hd.2 mc.2 else hd.1 mc,
   fun c => match u c with
    | some m => hd.1 (m, c)
    | none => hd.2 c)

lemma swapHD_invol [DecidableEq M] (u : CT → Option M) (hd : (M × CT → K) × (CT → K)) :
    swapHD u (swapHD u hd) = hd := by
  obtain ⟨h, d⟩ := hd
  simp only [swapHD, Prod.mk.injEq]
  constructor
  · funext mc
    obtain ⟨m, c⟩ := mc
    simp only
    rcases hu : u c with _ | m'
    · simp
    · by_cases hm : m' = m
      · subst hm; simp
      · simp [hm]
  · funext c
    rcases hu : u c with _ | m'
    · simp [hu]
    · simp [hu]

lemma run_record_some {Q R α : Type} (O : Option M → Q → R × Option M) (A : Q → R)
    (h1 : ∀ s q, (O s q).1 = A q) (h2 : ∀ x q, (O (some x) q).2 = some x)
    (c : OComp Q R α) (x : M) : c.run O (some x) = (c.eval A, some x) := by
  induction c with
  | ret a => rfl
  | query q k ih =>
    simp only [OComp.run, OComp.eval, h1, h2]
    exact ih _

lemma run_record {Q R α : Type} (O : Option M → Q → R × Option M) (A : Q → R)
    (gq : Q → Option M)
    (h1 : ∀ s q, (O s q).1 = A q) (h2 : ∀ x q, (O (some x) q).2 = some x)
    (h3 : ∀ q, (O none q).2 = gq q) (c : OComp Q R α) :
    c.run O none = (c.eval A, (c.queries A).findSome? gq) := by
  induction c with
  | ret a => rfl
  | query q k ih =>
    simp only [OComp.run, OComp.eval, OComp.queries, h1, h3]
    rcases hg : gq q with _ | x
    · simp only [List.findSome?_cons, hg]; exact ih _
    · simp only [List.findSome?_cons, hg]
      exact run_record_some O A h1 h2 _ x

lemma findSome_eq {Q : Type} (gq : Q → Option M) (L : List Q) (x : Q) (m : M) (hx : x ∈ L)
    (hgx : gq x = some m) (huniq : ∀ y m', gq y = some m' → m' = m) :
    L.findSome? gq = some m := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    simp only [List.findSome?_cons]
    rcases hy : gq y with _ | m'
    · simp only
      rcases List.mem_cons.mp hx with h | h
      · subst h; rw [hgx] at hy; simp at hy
      · exact ih h
    · simp only; rw [huniq y m' hy]

/-- The answer of `redU`'s handler (it does not depend on the state). -/
def uAns [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (O : OWQ X M CT → OWR Y) (q : KQ X (M × CT) CT) : KR Y K :=
  ((uH e h d cs none q).eval O).1

lemma uH_fst [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (O : OWQ X M CT → OWR Y) (st : Option M) (q : KQ X (M × CT) CT) :
    ((uH e h d cs st q).eval O).1 = uAns e h d cs O q := by
  unfold uAns
  rcases q with x | mc | c
  · simp only [uH, OComp.eval_query]; split <;> rfl
  · rfl
  · cases e <;> rfl

lemma uH_snd_some [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (O : OWQ X M CT → OWR Y) (x : M) (q : KQ X (M × CT) CT) :
    ((uH e h d cs (some x) q).eval O).2 = some x := by
  rcases q with x | mc | c
  · simp only [uH, OComp.eval_query]; split <;> rfl
  · rfl
  · cases e <;> rfl

/-- `redU`'s output as a function of the query transcript. -/
lemma redU_out [DecidableEq M] [Fintype M] [Nonempty M] [DecidableEq CT] [Fintype CT]
    [Fintype K] [Nonempty K] (e : Bool) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (ω : B.Ω) (h : M × CT → K) (d : CT → K) (k : K) (m0 : M) (pk : PK) (cs : CT)
    (O : OWQ X M CT → OWR Y) :
    ((redU e B).comp (ω, h, d, k, m0) (pk, cs)).eval O =
      (((B.comp ω (pk, cs, k)).queries (uAns e h d cs O)).findSome?
        (fun q => ((uH e h d cs none q).eval O).2)).getD m0 := by
  show ((OComp.sim (uH e h d cs) (B.comp ω (pk, cs, k)) none).bind
      (fun p => .ret (p.2.getD m0))).eval O = _
  rw [OComp.eval_bind, OComp.eval_ret, OComp.eval_sim]
  rw [run_record _ (uAns e h d cs O) _ (fun s q => uH_fst e h d cs O s q)
    (fun x q => uH_snd_some e h d cs O x q) (fun q => rfl)]

/-- Under the coupling, the real `U^⊥` oracle with `H = (swapHD u (h', d)).1` is `redU`'s
simulation. -/
lemma uperp_oracle [DecidableEq M] [DecidableEq CT] (F : (X → Y) → PKE KC RC PK SK M CT)
    (g : X → Y) (h : M × CT → K) (d : CT → K) (sk : SK) (cs : CT) (q : KQ X (M × CT) CT) :
    kemO (Uperp F) g (swapHD ((F g).dec sk) (h, d)).1 sk cs q =
      uAns true h d cs (owO F g sk cs) q := by
  unfold uAns
  rcases q with x | mc | c
  · rfl
  · simp only [kemO, uH, owO, OComp.eval_query, OComp.eval_ret, bitOf, swapHD]
    by_cases hc : (F g).dec sk mc.2 = some mc.1 <;> simp [hc]
  · simp only [kemO, uH, owO, OComp.eval_query, OComp.eval_ret, bitOf, swapHD, Uperp,
      if_true]
    by_cases hc : c = cs
    · simp [hc]
    · simp only [hc, if_false, ne_eq, not_false_eq_true, true_and]
      rcases hu : (F g).dec sk c with _ | m
      · simp
      · simp

end U

end CityFO

-- ===== UPerp =====

namespace CityFO

open Classical

namespace OComp
lemma bounded_false {Q R α : Type} (c : OComp Q R α) (n : ℕ) : c.Bounded (fun _ => false) n := by
  induction c with
  | ret a => trivial
  | query q k ih => simp only [OComp.Bounded]; exact fun r => ih r
end OComp

section U
variable {KC RC PK SK M CT K X Y : Type}

lemma uH_costG [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (s : Option M) (q : KQ X (M × CT) CT) :
    (uH (Y := Y) e h d cs s q).Bounded owIsG
      ((if kIsG q then 1 else 0) + (if (fun _ => false) q then 0 else 0)) := by
  rcases q with x | mc | c
  · simp only [uH, OComp.Bounded, owIsG, kIsG, if_true]
    refine ⟨by norm_num, fun r => ?_⟩; split <;> trivial
  · simp only [uH, OComp.Bounded, owIsG, kIsG]; simp
  · cases e <;> simp [uH, OComp.Bounded, owIsG, kIsG]

lemma uH_costP [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (s : Option M) (q : KQ X (M × CT) CT) :
    (uH (Y := Y) e h d cs s q).Bounded owIsP
      ((if kIsH q then 1 else 0) + (if (fun _ => false) q then 0 else 0)) := by
  rcases q with x | mc | c
  · simp only [uH, OComp.Bounded, owIsP, kIsH]
    simp only [Bool.false_eq_true, if_false]
    intro r; split <;> trivial
  · simp [uH, OComp.Bounded, owIsP, kIsH]
  · cases e <;> simp [uH, OComp.Bounded, owIsP, kIsH]

lemma uH_costV [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (s : Option M) (q : KQ X (M × CT) CT) :
    (uH (Y := Y) e h d cs s q).Bounded owIsV
      ((if (e && kIsD q) then 1 else 0) + (if (fun _ => false) q then 0 else 0)) := by
  rcases q with x | mc | c
  · simp only [uH, OComp.Bounded, owIsV, kIsD]
    simp only [Bool.false_eq_true, if_false, Bool.and_false]
    intro r; split <;> trivial
  · simp [uH, OComp.Bounded, owIsV, kIsD]
  · cases e <;> simp [uH, OComp.Bounded, owIsV, kIsD]

lemma redU_bounded [DecidableEq M] [Fintype M] [Nonempty M] [DecidableEq CT] [Fintype CT]
    [Fintype K] [Nonempty K] (e : Bool) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (p : OWQ X M CT → Bool) (pin : KQ X (M × CT) CT → Bool) (n : ℕ)
    (hB : B.Bounded pin n)
    (hh : ∀ (h : M × CT → K) (d : CT → K) (cs : CT) (s : Option M) (q : KQ X (M × CT) CT),
      (uH (Y := Y) e h d cs s q).Bounded p
      ((if pin q then 1 else 0) + (if (fun _ => false) q then 0 else 0))) :
    (redU e B).Bounded p n := by
  intro w i
  have hs := OComp.bounded_sim (uH (Y := Y) e w.2.1 w.2.2.1 i.2) p pin (fun _ => false) 1 0
    (hh _ _ _) (B.comp w.1 (i.1, i.2, w.2.2.2.1)) n 0 (hB _ _) (OComp.bounded_false _ 0) none
  have := OComp.bounded_bind (b := 0) _ (fun pr : Bool × Option M =>
    (OComp.ret (pr.2.getD w.2.2.2.2) : OComp (OWQ X M CT) (OWR Y) M)) hs (fun _ => trivial)
  simp only [one_mul, mul_zero, add_zero] at this
  exact this

/-- Real-world coins vs. OW coins: the event `dec(c*) ≠ m*` has probability `failAvg`. -/
lemma prob_fail_W [DecidableEq X] [Fintype X] [Fintype Y] [Fintype KC] [Fintype RC]
    [Fintype M] [DecidableEq M] [Fintype CT] [DecidableEq CT] [Fintype K] [Nonempty K] (Ω : Type) [Fintype Ω]
    [Nonempty Ω] (F : (X → Y) → PKE KC RC PK SK M CT) :
    prob (fun w : Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K =>
      (F w.2.1).dec ((F w.2.1).keygen w.2.2.2.1).2
        ((F w.2.1).enc ((F w.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1.1 w.2.2.2.2.1.2) ≠
          some w.2.2.2.2.1.1) = failAvg F := by
  let e : (Ω × (M × CT → K) × K) × ((X → Y) × KC × M × RC) ≃
      Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K :=
    { toFun := fun x => (x.1.1, x.2.1, x.1.2.1, x.2.2.1, (x.2.2.2.1, x.2.2.2.2), x.1.2.2)
      invFun := fun w => ((w.1, w.2.2.1, w.2.2.2.2.2), (w.2.1, w.2.2.2.1, w.2.2.2.2.1.1,
        w.2.2.2.2.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := prob_equiv e (fun w : Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K =>
      (F w.2.1).dec ((F w.2.1).keygen w.2.2.2.1).2
        ((F w.2.1).enc ((F w.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1.1 w.2.2.2.2.1.2) ≠
          some w.2.2.2.2.1.1)
  rw [← h1]
  exact prob_marg_right (fun y : (X → Y) × KC × M × RC =>
    (F y.1).dec ((F y.1).keygen y.2.1).2 ((F y.1).enc ((F y.1).keygen y.2.1).1 y.2.2.1 y.2.2.2) ≠
      some y.2.2.1)

end U

end CityFO

-- ===== UPerpMain =====

namespace CityFO

open Classical

section U
variable {KC RC PK SK M CT K X Y : Type}

theorem Uperp_cca' [DecidableEq X] [Fintype X] [Fintype Y]
    [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT]
    [DecidableEq CT] [Fintype K] [Nonempty K] (F : (X → Y) → PKE KC RC PK SK M CT)
    (qG qH qD : ℕ) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) (hD : B.Bounded kIsD qD) :
    (redU true B).Bounded owIsG qG ∧ (redU true B).Bounded owIsP qH ∧
      (redU true B).Bounded owIsV qD ∧
      advCCA (Uperp F) B ≤ failAvg F + advOW F (redU true B) := by
  refine ⟨redU_bounded true B _ _ qG hG (fun h d cs s q => uH_costG true h d cs s q),
    redU_bounded true B _ _ qH hH (fun h d cs s q => uH_costP true h d cs s q),
    redU_bounded true B _ _ qD (by simpa using hD) (fun h d cs s q => uH_costV true h d cs s q),
    ?_⟩
  have hA := stepA (Uperp F) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun g h h' sk c hh => by simp only [Uperp]; congr 1; funext m; exact hh m) B
  let ok : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K → Prop := fun w : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K => (F w.2.1).dec ((F w.2.1).keygen w.2.2.2.1).2
        ((F w.2.1).enc ((F w.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1.1 w.2.2.2.2.1.2) =
          some w.2.2.2.2.1.1
  let Q1 : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K → Prop := fun w =>
      ∃ q ∈ (B.comp w.1 (((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1,
          ((Uperp F w.2.1 w.2.2.1).encap ((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1, w.2.2.2.2.2)).queries
        (kemO (Uperp F) w.2.1 w.2.2.1 ((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).2
          ((Uperp F w.2.1 w.2.2.1).encap ((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1),
        q = .inr (.inl (w.2.2.2.2.1.1,
          ((Uperp F w.2.1 w.2.2.1).encap ((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1))
  have hsplit : prob Q1 ≤ prob (fun w => Q1 w ∧ ok w) + prob (fun w => ¬ ok w) := by
    refine le_trans (prob_mono (F := fun w => (Q1 w ∧ ok w) ∨ ¬ ok w) ?_) (prob_or_le _ _)
    intro w hw; by_cases h : ok w
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr h
  have hB : prob (fun w => ¬ ok w) = failAvg F := by
    exact prob_fail_W B.Ω F
  have hC : prob (fun w => Q1 w ∧ ok w) ≤ advOW F (redU true B) := by
    let V := (redU true B).Ω × (X → Y) × KC × M × RC
    let uf : (X → Y) → KC → CT → Option M := fun g kc => (F g).dec ((F g).keygen kc).2
    let ψ : V ≃ (B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K) × ((CT → K) × M) :=
      { toFun := fun v =>
          ((v.1.1, v.2.1, (swapHD (uf v.2.1 v.2.2.1) (v.1.2.1, v.1.2.2.1)).1, v.2.2.1,
              (v.2.2.2.1, v.2.2.2.2), v.1.2.2.2.1),
            ((swapHD (uf v.2.1 v.2.2.1) (v.1.2.1, v.1.2.2.1)).2, v.1.2.2.2.2))
        invFun := fun x =>
          ((x.1.1, (swapHD (uf x.1.2.1 x.1.2.2.2.1) (x.1.2.2.1, x.2.1)).1,
              (swapHD (uf x.1.2.1 x.1.2.2.2.1) (x.1.2.2.1, x.2.1)).2, x.1.2.2.2.2.2, x.2.2),
            x.1.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1.1, x.1.2.2.2.2.1.2)
        left_inv := fun v => by
          simp only [Prod.mk.eta, swapHD_invol]; try rfl
        right_inv := fun x => by
          simp only [Prod.mk.eta, swapHD_invol]; try rfl }
    have e1 := prob_marg_left (β := (CT → K) × M)
      (fun w : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K => Q1 w ∧ ok w)
    have e2 := prob_equiv ψ (fun x => Q1 x.1 ∧ ok x.1)
    rw [← e1, ← e2]
    unfold advOW
    apply prob_mono
    intro v hv
    obtain ⟨⟨ω, h', d, k, m0⟩, g, kc, m, r⟩ := v
    obtain ⟨⟨q, hq, hqe⟩, hok⟩ := hv
    simp only [ψ, Equiv.coe_fn_mk] at hq hqe hok
    show owOut F (redU true B) ((ω, h', d, k, m0), g, kc, m, r) = m
    unfold owOut
    simp only
    rw [redU_out]
    have horacle : uAns true h' d ((F g).enc ((F g).keygen kc).1 m r)
        (owO F g ((F g).keygen kc).2 ((F g).enc ((F g).keygen kc).1 m r)) =
        kemO (Uperp F) g (swapHD (uf g kc) (h', d)).1 ((F g).keygen kc).2
          ((F g).enc ((F g).keygen kc).1 m r) := by
      funext q; exact (uperp_oracle F g h' d _ _ q).symm
    rw [horacle]
    have hq' : q ∈ (B.comp ω (((F g).keygen kc).1, (F g).enc ((F g).keygen kc).1 m r, k)).queries
        (kemO (Uperp F) g (swapHD (uf g kc) (h', d)).1 ((F g).keygen kc).2
          ((F g).enc ((F g).keygen kc).1 m r)) := hq
    have hqe' : q = .inr (.inl (m, (F g).enc ((F g).keygen kc).1 m r)) := hqe
    have hok' : (F g).dec ((F g).keygen kc).2 ((F g).enc ((F g).keygen kc).1 m r) = some m := hok
    clear hq hqe hok
    rw [findSome_eq _ _ q m hq']
    · rfl
    · subst hqe'
      simp only [uH, owO, OComp.eval_query, OComp.eval_ret, bitOf]
      simp [hok']
    · intro y m' hy
      rcases y with x | mc | c
      · simp only [uH, owO, OComp.eval_query] at hy; simp at hy
      · simp only [uH, owO, OComp.eval_query, OComp.eval_ret, bitOf] at hy
        by_cases h1 : (F g).dec ((F g).keygen kc).2 mc.2 = some mc.1
        · by_cases h2 : mc.2 = (F g).enc ((F g).keygen kc).1 m r
          · simp [h2] at hy
            rw [hok'] at hy
            rw [← hy.2]; exact (Option.some.inj hy.1).symm
          · simp [h2] at hy
        · simp [h1] at hy
      · simp [uH, owO] at hy
  have hA' : advCCA (Uperp F) B ≤ prob Q1 := hA
  linarith

end U

end CityFO

-- ===== UNp =====

namespace CityFO

open Classical

section U
variable {KC RC PK SK M CT K X Y : Type}

/-- First message coordinate of an `H`-query (junk otherwise). -/
noncomputable def hFst [Nonempty M] : KQ X (M × CT) CT → M
  | .inr (.inl mc) => mc.1
  | _ => Classical.arbitrary M

lemma unp_oracle [DecidableEq M] [DecidableEq CT] [Nonempty M]
    (F : (X → Y) → PKE KC RC PK SK M CT)
    (g : X → Y) (h : M × CT → K) (d : CT → K) (sk : SK) (s : M) (cs : CT)
    (q : KQ X (M × CT) CT) (hq : ¬ (kIsH q = true ∧ hFst q = s)) :
    uAns false h d cs (owO F g sk cs) q =
      kemO (Unp F) g (swapHD (fun c => some (((F g).dec sk c).getD s)) (h, d)).1 (sk, s) cs q := by
  unfold uAns
  rcases q with x | mc | c
  · rfl
  · simp only [kIsH, hFst, true_and] at hq
    simp only [kemO, uH, owO, OComp.eval_query, OComp.eval_ret, bitOf, swapHD]
    by_cases h1 : (F g).dec sk mc.2 = some mc.1
    · simp [h1]
    · have h2 : ¬ (((F g).dec sk mc.2).getD s = mc.1) := by
        intro e
        rcases hdd : (F g).dec sk mc.2 with _ | m
        · rw [hdd] at e; exact hq e.symm
        · rw [hdd] at e h1; simp at e; exact h1 (by rw [e])
      simp [h1, h2]
  · simp only [kemO, uH, Unp, OComp.eval_ret, swapHD, Bool.false_eq_true, if_false]
    by_cases hc : c = cs
    · simp [hc]
    · simp only [hc, if_false]
      rcases hu : (F g).dec sk c with _ | m
      · simp
      · simp

theorem Unotperp_cca' [DecidableEq X] [Fintype X] [Fintype Y]
    [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT]
    [DecidableEq CT] [Fintype K] [Nonempty K] (F : (X → Y) → PKE KC RC PK SK M CT)
    (qG qH : ℕ) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) :
    (redU false B).Bounded owIsG qG ∧ (redU false B).Bounded owIsP qH ∧
      (redU false B).Bounded owIsV 0 ∧
      advCCA (Unp F) B ≤ (qH : ℝ) / Fintype.card M + failAvg F + advOW F (redU false B) := by
  have hfalse : (fun q : KQ X (M × CT) CT => false && kIsD q) = fun _ => false := by
    funext q; simp
  refine ⟨redU_bounded false B _ _ qG hG (fun h d cs s q => uH_costG false h d cs s q),
    redU_bounded false B _ _ qH hH (fun h d cs s q => uH_costP false h d cs s q),
    redU_bounded false B _ _ 0 (by rw [hfalse]; intro ω i; exact OComp.bounded_false _ 0)
      (fun h d cs s q => uH_costV false h d cs s q), ?_⟩
  have hA := stepA (Unp F) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun g h h' sk c hh => by
      simp only [Unp]; congr 1; split <;> exact hh _) B
  let ok : B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K → Prop := fun w =>
    (F w.2.1).dec ((F w.2.1).keygen w.2.2.2.1.1).2
        ((F w.2.1).enc ((F w.2.1).keygen w.2.2.2.1.1).1 w.2.2.2.2.1.1 w.2.2.2.2.1.2) =
          some w.2.2.2.2.1.1
  let Q1 : B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K → Prop := fun w =>
      ∃ q ∈ (B.comp w.1 (((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1,
          ((Unp F w.2.1 w.2.2.1).encap ((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1, w.2.2.2.2.2)).queries
        (kemO (Unp F) w.2.1 w.2.2.1 ((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).2
          ((Unp F w.2.1 w.2.2.1).encap ((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1),
        q = .inr (.inl (w.2.2.2.2.1.1,
          ((Unp F w.2.1 w.2.2.1).encap ((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1))
  have hA' : advCCA (Unp F) B ≤ prob Q1 := hA
  have hsplit : prob Q1 ≤ prob (fun w => Q1 w ∧ ok w) + prob (fun w => ¬ ok w) := by
    refine le_trans (prob_mono (F := fun w => (Q1 w ∧ ok w) ∨ ¬ ok w) ?_) (prob_or_le _ _)
    intro w hw; by_cases h : ok w
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr h
  have hB : prob (fun w => ¬ ok w) = failAvg F := by
    have h0 := prob_fail_W (B.Ω × M) F (K := K)
    let e : B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K ≃
        (B.Ω × M) × (X → Y) × (M × CT → K) × KC × (M × RC) × K :=
      { toFun := fun w => ((w.1, w.2.2.2.1.2), w.2.1, w.2.2.1, w.2.2.2.1.1, w.2.2.2.2.1,
          w.2.2.2.2.2)
        invFun := fun x => (x.1.1, x.2.1, x.2.2.1, (x.2.2.2.1, x.1.2), x.2.2.2.2.1, x.2.2.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← h0, ← prob_equiv e]
    rfl
  have hC : prob (fun w => Q1 w ∧ ok w) ≤
      advOW F (redU false B) + (qH : ℝ) / Fintype.card M := by
    let uf : (X → Y) → KC → M → CT → Option M := fun g kc s c =>
      some (((F g).dec ((F g).keygen kc).2 c).getD s)
    let ψ : ((redU false B).Ω × (X → Y) × KC × M × RC) × M ≃
        (B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K) × ((CT → K) × M) :=
      { toFun := fun y =>
          ((y.1.1.1, y.1.2.1, (swapHD (uf y.1.2.1 y.1.2.2.1 y.2) (y.1.1.2.1, y.1.1.2.2.1)).1,
              (y.1.2.2.1, y.2), (y.1.2.2.2.1, y.1.2.2.2.2), y.1.1.2.2.2.1),
            ((swapHD (uf y.1.2.1 y.1.2.2.1 y.2) (y.1.1.2.1, y.1.1.2.2.1)).2, y.1.1.2.2.2.2))
        invFun := fun x =>
          (((x.1.1, (swapHD (uf x.1.2.1 x.1.2.2.2.1.1 x.1.2.2.2.1.2) (x.1.2.2.1, x.2.1)).1,
              (swapHD (uf x.1.2.1 x.1.2.2.2.1.1 x.1.2.2.2.1.2) (x.1.2.2.1, x.2.1)).2,
              x.1.2.2.2.2.2, x.2.2),
            x.1.2.1, x.1.2.2.2.1.1, x.1.2.2.2.2.1.1, x.1.2.2.2.2.1.2), x.1.2.2.2.1.2)
        left_inv := fun v => by
          simp only [Prod.mk.eta, swapHD_invol]; try rfl
        right_inv := fun x => by
          simp only [Prod.mk.eta, swapHD_invol]; try rfl }
    have e1 := prob_marg_left (β := (CT → K) × M)
      (fun w : B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K => Q1 w ∧ ok w)
    have e2 := prob_equiv ψ (fun x => Q1 x.1 ∧ ok x.1)
    rw [← e1, ← e2]
    let win : (redU false B).Ω × (X → Y) × KC × M × RC → Prop := fun v =>
      owOut F (redU false B) v = v.2.2.2.1
    let Bad : ((redU false B).Ω × (X → Y) × KC × M × RC) × M → Prop := fun y =>
      ∃ q ∈ (B.comp y.1.1.1 (((F y.1.2.1).keygen y.1.2.2.1).1,
          (F y.1.2.1).enc ((F y.1.2.1).keygen y.1.2.2.1).1 y.1.2.2.2.1 y.1.2.2.2.2,
          y.1.1.2.2.2.1)).queries
        (uAns false y.1.1.2.1 y.1.1.2.2.1
          ((F y.1.2.1).enc ((F y.1.2.1).keygen y.1.2.2.1).1 y.1.2.2.2.1 y.1.2.2.2.2)
          (owO F y.1.2.1 ((F y.1.2.1).keygen y.1.2.2.1).2
            ((F y.1.2.1).enc ((F y.1.2.1).keygen y.1.2.2.1).1 y.1.2.2.2.1 y.1.2.2.2.2))),
        kIsH q = true ∧ hFst q = y.2
    have hwin : prob (fun y : ((redU false B).Ω × (X → Y) × KC × M × RC) × M => win y.1) =
        advOW F (redU false B) := prob_marg_left win
    have hbad : prob Bad ≤ (qH : ℝ) / Fintype.card M := by
      let Wr := (M × CT → K) × (CT → K) × K × M × (X → Y) × KC × M × RC
      let e : B.Ω × Wr × M ≃ ((redU false B).Ω × (X → Y) × KC × M × RC) × M :=
        { toFun := fun x => (((x.1, x.2.1.1, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1),
            x.2.1.2.2.2.2.1, x.2.1.2.2.2.2.2.1, x.2.1.2.2.2.2.2.2.1, x.2.1.2.2.2.2.2.2.2), x.2.2)
          invFun := fun y => (y.1.1.1, (y.1.1.2.1, y.1.1.2.2.1, y.1.1.2.2.2.1, y.1.1.2.2.2.2,
            y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.1.2.2.2.2), y.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← prob_equiv e]
      exact guess_gen B
        (fun wr : Wr => (((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).1,
          (F wr.2.2.2.2.1).enc ((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).1 wr.2.2.2.2.2.2.1
            wr.2.2.2.2.2.2.2, wr.2.2.1))
        (fun wr : Wr => uAns false wr.1 wr.2.1
          ((F wr.2.2.2.2.1).enc ((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).1 wr.2.2.2.2.2.2.1
            wr.2.2.2.2.2.2.2)
          (owO F wr.2.2.2.2.1 ((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).2
            ((F wr.2.2.2.2.1).enc ((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).1 wr.2.2.2.2.2.2.1
              wr.2.2.2.2.2.2.2)))
        hFst kIsH qH hH
    have hpt : ∀ y, (Q1 (ψ y).1 ∧ ok (ψ y).1) → win y.1 ∨ Bad y := by
      rintro ⟨⟨⟨ω, h', d, k, m0⟩, g, kc, m, r⟩, s⟩ ⟨⟨q, hq, hqe⟩, hok⟩
      by_cases hb : Bad ((⟨ω, h', d, k, m0⟩, g, kc, m, r), s)
      · exact Or.inr hb
      left
      simp only [ψ, Equiv.coe_fn_mk] at hq hqe hok
      have hq' : q ∈ (B.comp ω (((F g).keygen kc).1, (F g).enc ((F g).keygen kc).1 m r, k)).queries
          (kemO (Unp F) g (swapHD (uf g kc s) (h', d)).1 (((F g).keygen kc).2, s)
            ((F g).enc ((F g).keygen kc).1 m r)) := hq
      have hqe' : q = .inr (.inl (m, (F g).enc ((F g).keygen kc).1 m r)) := hqe
      have hok' : (F g).dec ((F g).keygen kc).2 ((F g).enc ((F g).keygen kc).1 m r) = some m := hok
      clear hq hqe hok
      have hcong := OComp.eval_congr_noBad
        (uAns false h' d ((F g).enc ((F g).keygen kc).1 m r)
          (owO F g ((F g).keygen kc).2 ((F g).enc ((F g).keygen kc).1 m r)))
        (kemO (Unp F) g (swapHD (uf g kc s) (h', d)).1 (((F g).keygen kc).2, s)
            ((F g).enc ((F g).keygen kc).1 m r))
        (fun q => kIsH q = true ∧ hFst q = s)
        (fun q hq => unp_oracle F g h' d _ s _ q hq)
        (B.comp ω (((F g).keygen kc).1, (F g).enc ((F g).keygen kc).1 m r, k))
        (fun q hq hb' => hb ⟨q, hq, hb'⟩)
      rw [← hcong.2] at hq'
      show owOut F (redU false B) ((ω, h', d, k, m0), g, kc, m, r) = m
      unfold owOut
      simp only
      rw [redU_out]
      rw [findSome_eq _ _ q m hq']
      · rfl
      · subst hqe'
        simp only [uH, owO, OComp.eval_query, OComp.eval_ret, bitOf]
        simp [hok']
      · intro y m' hy
        rcases y with x | mc | c
        · simp only [uH, owO, OComp.eval_query] at hy; simp at hy
        · simp only [uH, owO, OComp.eval_query, OComp.eval_ret, bitOf] at hy
          by_cases h2 : mc.2 = (F g).enc ((F g).keygen kc).1 m r
          · simp [h2] at hy
            rw [hok'] at hy
            rw [← hy.2]; exact (Option.some.inj hy.1).symm
          · simp [h2] at hy
        · simp [uH, owO] at hy
    calc prob (fun y => Q1 (ψ y).1 ∧ ok (ψ y).1)
        ≤ prob (fun y : ((redU false B).Ω × (X → Y) × KC × M × RC) × M => win y.1 ∨ Bad y) :=
          prob_mono hpt
      _ ≤ _ := prob_or_le _ _
      _ ≤ _ := by rw [hwin]; linarith
  linarith

end U

end CityFO

-- ===== Comp =====
namespace CityFO
theorem spread_one {KC RC PK SK M CT : Type} [Fintype RC] (E : PKE KC RC PK SK M CT) : E.Spread 1 := by
  intro kc m c
  unfold prob
  by_cases h : Fintype.card RC = 0
  · simp [h]
  · rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_le_univ _

theorem fo_composite' {KC RC PK SK M CT K : Type} [Fintype KC] [Fintype RC] [Nonempty RC]
    [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT] [DecidableEq CT] [Fintype K]
    [Nonempty K] (E : PKE KC RC PK SK M CT) (qG qH : ℕ)
    (B : OAdv (PK × CT × K) (KQ M (M × CT) CT) (KR RC K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) :
    advCCA (Unp (TF E)) B ≤
      (qH : ℝ) / Fintype.card M + (qG + qH + 2 : ℝ) * corrErr E +
        (qG + qH + 1 : ℝ) * advOWCPA E (foRed E false (qG + qH) B) := by
  obtain ⟨h1, h2, h3, h4⟩ := Unotperp_cca' (TF E) qG qH B hG hH
  have h5 := T_owpcva' E 1 zero_le_one (spread_one E) qG qH 0 (redU false B) h1 h2 h3
  have h6 := T_correct' E
  simp only [foRed]
  push_cast at *
  nlinarith

theorem fo_explicit' {KC RC PK SK M CT K : Type} [Fintype KC] [Fintype RC] [Nonempty RC]
    [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT] [DecidableEq CT] [Fintype K]
    [Nonempty K] (E : PKE KC RC PK SK M CT) (s : ℝ) (hs0 : 0 ≤ s) (hs : E.Spread s) (qG qH qD : ℕ)
    (B : OAdv (PK × CT × K) (KQ M (M × CT) CT) (KR RC K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) (hD : B.Bounded kIsD qD) :
    advCCA (Uperp (TF E)) B ≤
      (qG + qH + 2 : ℝ) * corrErr E + qD * s +
        (qG + qH + 1 : ℝ) * advOWCPA E (foRed E true (qG + qH) B) := by
  obtain ⟨h1, h2, h3, h4⟩ := Uperp_cca' (TF E) qG qH qD B hG hH hD
  have h5 := T_owpcva' E s hs0 hs qG qH qD (redU true B) h1 h2 h3
  have h6 := T_correct' E
  simp only [foRed]
  push_cast at *
  nlinarith
end CityFO

open CityFO in
theorem solution {KC RC PK SK M CT K : Type} [Fintype KC] [Fintype RC] [Nonempty RC]
    [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT] [DecidableEq CT] [Fintype K]
    [Nonempty K] (E : PKE KC RC PK SK M CT) (s : ℝ) (hs0 : 0 ≤ s) (hs : E.Spread s) (qG qH qD : ℕ)
    (B : OAdv (PK × CT × K) (KQ M (M × CT) CT) (KR RC K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) (hD : B.Bounded kIsD qD) :
    advCCA (Uperp (TF E)) B ≤
      (qG + qH + 2 : ℝ) * corrErr E + qD * s +
        (qG + qH + 1 : ℝ) * advOWCPA E (foRed E true (qG + qH) B) := by
  apply CityFO.fo_explicit' <;> assumption
