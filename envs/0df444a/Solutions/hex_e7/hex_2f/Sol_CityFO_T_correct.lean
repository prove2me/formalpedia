-- Prove2me | solution 1 for CityFO.T_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:16.10227+00:00
-- url     : https://prove2.me/submissions/e5c79073-d12b-4773-9c90-6253fa628db6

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

open CityFO in
theorem solution {KC RC PK SK M CT : Type} [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M]
    [DecidableEq CT] (E : PKE KC RC PK SK M CT) :
    failAvg (TF E) ≤ corrErr E := by
  apply CityFO.T_correct' <;> assumption
