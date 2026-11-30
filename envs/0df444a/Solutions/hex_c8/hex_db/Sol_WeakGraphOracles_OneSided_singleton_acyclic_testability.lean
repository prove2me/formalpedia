-- Prove2me | solution 1 for WeakGraphOracles.OneSided.singleton_acyclic_testability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:58:56.361868+00:00
-- url     : https://prove2.me/submissions/5dd0ea6a-dd17-4c3f-8f18-1ab772f775c5

import Mathlib
import Definitions.hex_5e.hex_98.Def_WeakGraphOracles_OneSided_testing
set_option autoImplicit false
namespace WeakGraphOracles.OneSided
namespace W8
open scoped ENNReal
noncomputable def prob {X : Type} (μ : PMF X) (P : X → Prop) : ℝ≥0∞ :=
  μ.toOuterMeasure {x | P x}
lemma eventProbability_eq {X : Type} (μ : PMF X) (P : X → Prop) :
    eventProbability μ P = (prob μ P).toReal := by
  classical
  unfold eventProbability prob
  congr 1
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_setOf_eq]
lemma prob_le_one {X : Type} (μ : PMF X) (P : X → Prop) : prob μ P ≤ 1 := by
  unfold prob
  calc μ.toOuterMeasure {x | P x} ≤ μ.toOuterMeasure Set.univ :=
        MeasureTheory.measure_mono (Set.subset_univ _)
    _ = 1 := μ.toOuterMeasure_apply_eq_one_iff _ |>.2 (Set.subset_univ _)
lemma prob_ne_top {X : Type} (μ : PMF X) (P : X → Prop) : prob μ P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one μ P)
lemma prob_mono {X : Type} (μ : PMF X) {P P' : X → Prop} (h : ∀ x, P x → P' x) :
    prob μ P ≤ prob μ P' :=
  MeasureTheory.measure_mono (fun x hx => h x hx)
lemma prob_mono_support {X : Type} (μ : PMF X) {P P' : X → Prop}
    (h : ∀ x ∈ μ.support, P x → P' x) : prob μ P ≤ prob μ P' := by
  unfold prob
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · by_cases hp : P x
    · simp [Set.indicator, hp, h x hx hp]
    · simp [Set.indicator, hp]
  · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [Set.indicator, this]
lemma prob_bind {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) :
    prob (μ.bind f) P = ∑' x, μ x * prob (f x) P :=
  PMF.toOuterMeasure_bind_apply _ _ _
lemma prob_map {X Y : Type} (μ : PMF X) (f : X → Y) (P : Y → Prop) :
    prob (μ.map f) P = prob μ (fun x => P (f x)) :=
  PMF.toOuterMeasure_map_apply _ _ _
lemma prob_pure {X : Type} (x : X) (P : X → Prop) [Decidable (P x)] :
    prob (PMF.pure x) P = if P x then 1 else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  simp
lemma prob_not {X : Type} (μ : PMF X) (P : X → Prop) :
    prob μ (fun x => ¬ P x) = 1 - prob μ P := by
  have h : prob μ P + prob μ (fun x => ¬ P x) = 1 := by
    unfold prob
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    have : ∀ x, ({x | P x} : Set X).indicator μ x + ({x | ¬ P x} : Set X).indicator μ x = μ x := by
      intro x
      by_cases hx : P x <;> simp [Set.indicator, hx]
    simp only [this]
    exact μ.tsum_coe
  rw [← h, ENNReal.add_sub_cancel_left (prob_ne_top μ P)]
lemma prob_or_le {X : Type} (μ : PMF X) (P P' : X → Prop) :
    prob μ (fun x => P x ∨ P' x) ≤ prob μ P + prob μ P' := by
  unfold prob
  have : {x | P x ∨ P' x} = {x | P x} ∪ {x | P' x} := rfl
  rw [this]
  exact MeasureTheory.measure_union_le _ _
lemma prob_bind_ge {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) (c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, c ≤ prob (f x) P) : c ≤ prob (μ.bind f) P := by
  rw [prob_bind]
  calc c = ∑' x, μ x * c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    _ ≤ ∑' x, μ x * prob (f x) P := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ μ.support
      · gcongr; exact h x hx
      · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [this]
lemma prob_bind_le {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) (c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, prob (f x) P ≤ c) : prob (μ.bind f) P ≤ c := by
  rw [prob_bind]
  calc ∑' x, μ x * prob (f x) P ≤ ∑' x, μ x * c := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ μ.support
        · gcongr; exact h x hx
        · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [this]
    _ = c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
lemma prob_eq_tsum {X : Type} (μ : PMF X) (P : X → Prop) :
    prob μ P = ∑' x, μ x * prob (PMF.pure x) P := by
  rw [← prob_bind, PMF.bind_pure]
lemma prob_of_forall {X : Type} (μ : PMF X) {P : X → Prop} (h : ∀ x, P x) : prob μ P = 1 := by
  unfold prob
  have : {x | P x} = Set.univ := Set.eq_univ_of_forall h
  rw [this]
  exact μ.toOuterMeasure_apply_eq_one_iff _ |>.2 (Set.subset_univ _)
lemma prob_of_forall_not {X : Type} (μ : PMF X) {P : X → Prop} (h : ∀ x, ¬ P x) :
    prob μ P = 0 := by
  unfold prob
  have : {x | P x} = ∅ := Set.eq_empty_of_forall_notMem h
  rw [this]
  exact MeasureTheory.measure_empty
lemma prob_pure_of {X : Type} (x : X) (P : X → Prop) (h : P x) : prob (PMF.pure x) P = 1 := by
  classical
  rw [prob_pure]; simp [h]
lemma prob_pure_of_not {X : Type} (x : X) (P : X → Prop) (h : ¬ P x) :
    prob (PMF.pure x) P = 0 := by
  classical
  rw [prob_pure]; simp [h]
inductive Prog (Q R α : Type) : Type 1
  | ret (a : α) : Prog Q R α
  | ask (q : Q) (k : R → Prog Q R α) : Prog Q R α
  | rand (β : Type) (μ : PMF β) (k : β → Prog Q R α) : Prog Q R α
namespace Prog
variable {Q R α β γ : Type}
def bind : Prog Q R α → (α → Prog Q R β) → Prog Q R β
  | ret a, f => f a
  | ask q k, f => ask q (fun r => bind (k r) f)
  | rand B μ k, f => rand B μ (fun b => bind (k b) f)
noncomputable def run (K : Q → PMF R) : Prog Q R α → PMF (α × List (Q × R))
  | ret a => PMF.pure (a, [])
  | ask q k => (K q).bind fun r => (run K (k r)).map fun o => (o.1, (q, r) :: o.2)
  | rand B μ k => μ.bind fun b => run K (k b)
@[simp] lemma run_ret (K : Q → PMF R) (a : α) : run K (ret a : Prog Q R α) = PMF.pure (a, []) := rfl
@[simp] lemma run_ask (K : Q → PMF R) (q : Q) (k : R → Prog Q R α) :
    run K (ask q k) = (K q).bind fun r => (run K (k r)).map fun o => (o.1, (q, r) :: o.2) := rfl
@[simp] lemma run_rand (K : Q → PMF R) (B : Type) (μ : PMF B) (k : B → Prog Q R α) :
    run K (rand B μ k) = μ.bind fun b => run K (k b) := rfl
theorem run_bind (K : Q → PMF R) (p : Prog Q R α) (f : α → Prog Q R β) :
    run K (p.bind f) =
      (run K p).bind fun o => (run K (f o.1)).map fun o' => (o'.1, o.2 ++ o'.2) := by
  induction p with
  | ret a =>
    simp only [bind, run_ret, PMF.pure_bind, List.nil_append]
    exact (PMF.map_id _).symm
  | ask q k ih =>
    simp only [bind, run_ask, ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map]
    congr 1; funext r
    congr 1; funext o
    simp only [Function.comp, PMF.map_comp]
    congr 1
  | rand B μ k ih =>
    simp only [bind, run_rand, ih, PMF.bind_bind]
inductive Bounded : Prog Q R α → ℕ → Prop
  | ret (a : α) (d : ℕ) : Bounded (ret a) d
  | ask (q : Q) (k : R → Prog Q R α) (d : ℕ) : (∀ r, Bounded (k r) d) → Bounded (ask q k) (d + 1)
  | rand (B : Type) (μ : PMF B) (k : B → Prog Q R α) (d : ℕ) :
      (∀ b, Bounded (k b) d) → Bounded (rand B μ k) d
theorem Bounded.mono {p : Prog Q R α} {d d' : ℕ} (h : Bounded p d) (hd : d ≤ d') :
    Bounded p d' := by
  induction h generalizing d' with
  | ret a d => exact Bounded.ret a d'
  | ask q k d _ ih =>
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := ⟨d' - 1, by omega⟩
    exact Bounded.ask q k d'' fun r => ih r (by omega)
  | rand B μ k d _ ih => exact Bounded.rand B μ k d' fun b => ih b hd
theorem Bounded.bind {p : Prog Q R α} {f : α → Prog Q R β} {d e : ℕ} (hp : Bounded p d)
    (hf : ∀ a, Bounded (f a) e) : Bounded (p.bind f) (d + e) := by
  induction hp with
  | ret a d => exact (hf a).mono (by omega)
  | ask q k d _ ih =>
    rw [show d + 1 + e = (d + e) + 1 by omega]
    exact Bounded.ask q _ _ fun r => ih r
  | rand B μ k d _ ih => exact Bounded.rand B μ _ _ fun b => ih b
inductive QueriesIn (S : Q → Prop) : Prog Q R α → Prop
  | ret (a : α) : QueriesIn S (ret a)
  | ask (q : Q) (k : R → Prog Q R α) : S q → (∀ r, QueriesIn S (k r)) → QueriesIn S (ask q k)
  | rand (B : Type) (μ : PMF B) (k : B → Prog Q R α) :
      (∀ b, QueriesIn S (k b)) → QueriesIn S (rand B μ k)
theorem QueriesIn.bind {S : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (hp : QueriesIn S p) (hf : ∀ a, QueriesIn S (f a)) : QueriesIn S (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | ask q k hq _ ih => exact QueriesIn.ask q _ hq fun r => ih r
  | rand B μ k _ ih => exact QueriesIn.rand B μ _ fun b => ih b
def seq (p q : Prog Q R Unit) : Prog Q R Unit := p.bind fun _ => q
def rep (p : Prog Q R Unit) : ℕ → Prog Q R Unit
  | 0 => ret ()
  | m + 1 => p.bind fun _ => rep p m
theorem Bounded.seq {p q : Prog Q R Unit} {d e : ℕ} (hp : Bounded p d) (hq : Bounded q e) :
    Bounded (p.seq q) (d + e) := hp.bind fun _ => hq
theorem Bounded.rep {p : Prog Q R Unit} {d : ℕ} (hp : Bounded p d) (m : ℕ) :
    Bounded (p.rep m) (m * d) := by
  induction m with
  | zero => exact Bounded.ret () _
  | succ m ih =>
    rw [show (m + 1) * d = d + m * d by ring]
    exact hp.bind fun _ => ih
theorem QueriesIn.seq {S : Q → Prop} {p q : Prog Q R Unit} (hp : QueriesIn S p)
    (hq : QueriesIn S q) : QueriesIn S (p.seq q) := hp.bind fun _ => hq
theorem QueriesIn.rep {S : Q → Prop} {p : Prog Q R Unit} (hp : QueriesIn S p) (m : ℕ) :
    QueriesIn S (p.rep m) := by
  induction m with
  | zero => exact QueriesIn.ret ()
  | succ m ih => exact hp.bind fun _ => ih
def MonoEvent (E : List (Q × R) → Prop) : Prop :=
  ∀ t₁ t₂, (E t₁ ∨ E t₂) → E (t₁ ++ t₂)
theorem prob_seq_left (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p q : Prog Q R Unit) :
    prob (run K p) (fun o => E o.2) ≤ prob (run K (p.seq q)) (fun o => E o.2) := by
  rw [seq, run_bind, prob_bind, prob_eq_tsum]
  refine ENNReal.tsum_le_tsum fun o => ?_
  gcongr
  by_cases h : E o.2
  · rw [prob_pure_of o (fun o => E o.2) h, prob_map, prob_of_forall]
    intro o'; exact hE _ _ (Or.inl h)
  · rw [prob_pure_of_not o (fun o => E o.2) h]; exact bot_le
theorem prob_seq_right (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p q : Prog Q R Unit) :
    prob (run K q) (fun o => E o.2) ≤ prob (run K (p.seq q)) (fun o => E o.2) := by
  rw [seq, run_bind]
  refine prob_bind_ge _ _ _ _ fun o _ => ?_
  rw [prob_map]
  exact prob_mono _ fun o' h => hE _ _ (Or.inr h)
theorem prob_rep (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p : Prog Q R Unit) (c : ℝ≥0∞) (hc : c ≤ prob (run K p) (fun o => E o.2)) (m : ℕ) :
    1 - (1 - c) ^ m ≤ prob (run K (p.rep m)) (fun o => E o.2) := by
  have key : ∀ m, prob (run K (p.rep m)) (fun o => ¬ E o.2) ≤ (1 - c) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [rep, run_ret, pow_zero]
      exact prob_le_one _ _
    | succ m ih =>
      simp only [rep]
      rw [run_bind, prob_bind]
      calc ∑' o, run K p o * prob ((run K (p.rep m)).map fun o' => (o'.1, o.2 ++ o'.2))
              (fun o => ¬ E o.2)
          ≤ ∑' o, run K p o * (prob (PMF.pure o) (fun o => ¬ E o.2) *
              prob (run K (p.rep m)) (fun o => ¬ E o.2)) := by
            refine ENNReal.tsum_le_tsum fun o => ?_
            gcongr
            rw [prob_map]
            by_cases h : E o.2
            · rw [prob_of_forall_not]
              · exact bot_le
              intro o' h'; exact h' (hE _ _ (Or.inl h))
            · rw [prob_pure_of o (fun o => ¬ E o.2) h, one_mul]
              exact prob_mono _ fun o' h' h'' => h' (hE _ _ (Or.inr h''))
        _ = prob (run K p) (fun o => ¬ E o.2) * prob (run K (p.rep m)) (fun o => ¬ E o.2) := by
            rw [prob_eq_tsum (run K p), ← ENNReal.tsum_mul_right]
            congr 1; funext o; ring
        _ ≤ (1 - c) * (1 - c) ^ m := by
            gcongr
            rw [prob_not]
            exact tsub_le_tsub_left hc _
        _ = (1 - c) ^ (m + 1) := by ring
  have h1 := key m
  rw [prob_not] at h1
  have hle := prob_le_one (run K (p.rep m)) (fun o => E o.2)
  calc 1 - (1 - c) ^ m ≤ 1 - (1 - prob (run K (p.rep m)) (fun o => E o.2)) :=
        tsub_le_tsub_left h1 _
    _ = prob (run K (p.rep m)) (fun o => E o.2) := ENNReal.sub_sub_cancel ENNReal.one_ne_top hle
noncomputable def piList {ι X : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X) :
    List ι → PMF (ι → X)
  | [] => PMF.pure fun _ => x0
  | i :: l => (μ i).bind fun x => (piList μ x0 l).map fun f => Function.update f i x
theorem piList_bind_eval {ι X Y : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X)
    (l : List ι) (i : ι) (hi : i ∈ l) (g : X → PMF Y) :
    (piList μ x0 l).bind (fun f => g (f i)) = (μ i).bind g := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [piList, PMF.bind_bind, PMF.bind_map]
    by_cases hij : i = j
    · subst hij
      congr 1; funext x
      simp only [Function.comp_def, Function.update_self]
      exact PMF.bind_const _ _
    · have hil : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h hij
        · exact h
      simp only [Function.comp_def, Function.update_of_ne hij]
      rw [ih hil]
      exact PMF.bind_const _ _
theorem piList_support {ι X : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X)
    (l : List ι) (f : ι → X) (hf : f ∈ (piList μ x0 l).support) (i : ι) :
    f i ∈ (μ i).support ∨ f i = x0 := by
  induction l generalizing f with
  | nil =>
    simp only [piList, PMF.support_pure, Set.mem_singleton_iff] at hf
    subst hf; exact Or.inr rfl
  | cons j l ih =>
    simp only [piList, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hf
    obtain ⟨x, hx, g, hg, rfl⟩ := hf
    by_cases hij : i = j
    · subst hij; left; simpa using hx
    · rw [Function.update_of_ne hij]; exact ih g hg
noncomputable def derandAux [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool) :
    Prog Q R α → List (Q × R) → (d : ℕ) → PMF (QueryTree Q R d)
  | ret _, pre, _ => PMF.pure (QueryTree.stop (acc pre))
  | ask _ _, pre, 0 => PMF.pure (QueryTree.stop (acc pre))
  | ask q k, pre, d + 1 =>
      (piList (fun r => derandAux acc (k r) (pre ++ [(q, r)]) d) (QueryTree.stop true)
        (Finset.univ : Finset R).toList).map (QueryTree.ask q)
  | rand _ μ k, pre, d => μ.bind fun b => derandAux acc (k b) pre d
noncomputable def toPolicy [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool)
    (p : Prog Q R α) (d : ℕ) : RandomPolicy Q R d :=
  derandAux acc p [] d
theorem executePolicy_toPolicy [Fintype R] [DecidableEq R] (K : Q → PMF R)
    (acc : List (Q × R) → Bool) (p : Prog Q R α) (d : ℕ) (hb : Bounded p d) :
    executePolicy K (toPolicy acc p d) = (run K p).map fun o => (acc o.2, o.2) := by
  have key : ∀ pre, (derandAux acc p pre d).bind (executeTree K) =
      (run K p).map fun o => (acc (pre ++ o.2), o.2) := by
    induction hb with
    | ret a d =>
      intro pre
      simp [derandAux, executeTree, run_ret, PMF.pure_bind, PMF.pure_map]
    | ask q k d _ ih =>
      intro pre
      simp only [derandAux, PMF.bind_map, run_ask, PMF.map_bind]
      have h1 : (executeTree K ∘ QueryTree.ask q) = fun f : R → QueryTree Q R d =>
          (K q).bind fun r => (executeTree K (f r)).map fun out => (out.1, (q, r) :: out.2) := by
        funext f; rfl
      rw [h1, PMF.bind_comm]
      congr 1; funext r
      rw [piList_bind_eval _ _ _ r (by simp) (fun t => (executeTree K t).map
        fun out => (out.1, (q, r) :: out.2)), ← PMF.map_bind, ih r, PMF.map_comp, PMF.map_comp]
      congr 1; funext o
      simp
    | rand B μ k d _ ih =>
      intro pre
      simp only [derandAux, PMF.bind_bind, run_rand, PMF.map_bind]
      congr 1; funext b
      exact ih b pre
  have := key []
  simpa [executePolicy, toPolicy] using this
theorem toPolicy_allowed [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool)
    (p : Prog Q R α) (d : ℕ) (S : Q → Prop) (hS : QueriesIn S p) :
    ∀ t ∈ (toPolicy acc p d).support, ∀ (P : {m : ℕ} → QueryTree Q R m → Prop),
      (∀ {m} (b : Bool), P (QueryTree.stop (q := m) b)) →
      (∀ {m} (a : Q) (next : R → QueryTree Q R m), S a → (∀ r, P (next r)) →
        P (QueryTree.ask a next)) → P t := by
  intro t ht P hstop hask
  suffices H : ∀ (p : Prog Q R α), QueriesIn S p → ∀ pre d (t : QueryTree Q R d),
      t ∈ (derandAux acc p pre d).support → P t from H p hS [] d t ht
  intro p
  induction p with
  | ret a =>
    intro _ pre d t ht
    simp only [derandAux, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht; exact hstop _
  | ask q k ih =>
    intro hS pre d t ht
    cases hS with
    | ask _ _ hq hk =>
    cases d with
    | zero =>
      simp only [derandAux, PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht; exact hstop _
    | succ d =>
      simp only [derandAux, PMF.support_map, Set.mem_image] at ht
      obtain ⟨f, hf, rfl⟩ := ht
      refine hask q f hq fun r => ?_
      rcases piList_support _ _ _ f hf r with h | h
      · exact ih r (hk r) _ _ _ h
      · rw [h]; exact hstop _
  | rand B μ k ih =>
    intro hS pre d t ht
    cases hS with
    | rand _ _ _ hk =>
    simp only [derandAux, PMF.mem_support_bind_iff] at ht
    obtain ⟨b, _, hb⟩ := ht
    exact ih b (hk b) _ _ _ hb
end Prog
def replyEquiv (n : ℕ) : Reply n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ (Fin n × Fin n) where
  toFun
    | .noEdge => Sum.inl ()
    | .isolated => Sum.inr (Sum.inl ())
    | .neighbor w => Sum.inr (Sum.inr (Sum.inl w))
    | .edge u v => Sum.inr (Sum.inr (Sum.inr (u, v)))
  invFun
    | Sum.inl () => .noEdge
    | Sum.inr (Sum.inl ()) => .isolated
    | Sum.inr (Sum.inr (Sum.inl w)) => .neighbor w
    | Sum.inr (Sum.inr (Sum.inr (u, v))) => .edge u v
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | w | ⟨u, v⟩ <;> rfl
noncomputable instance (n : ℕ) : Fintype (Reply n) := Fintype.ofEquiv _ (replyEquiv n).symm
instance (n : ℕ) : Fintype (Query n) :=
  Fintype.ofEquiv (Unit ⊕ Fin n)
    { toFun := fun x => match x with
        | Sum.inl () => Query.randomEdge
        | Sum.inr v => Query.randomNeighbor v
      invFun := fun q => match q with
        | Query.randomEdge => Sum.inl ()
        | Query.randomNeighbor v => Sum.inr v
      left_inv := by intro x; rcases x with ⟨⟩ | v <;> rfl
      right_inv := by intro q; cases q <;> rfl }
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => G.Adj v w).card
noncomputable def orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2
lemma card_orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (orientedEdges G).card = 2 * (edges G).card := by
  classical
  have h1 : (edges G) = G.edgeFinset := by unfold edges; congr
  rw [h1, ← G.sum_degrees_eq_twice_card_edges]
  unfold orientedEdges
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
open Classical in
lemma oracle_neighbor_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    oracle G (Query.randomNeighbor v) (Reply.neighbor w) =
      if G.Adj v w then ((deg G v : ℝ≥0∞))⁻¹ else 0 := by
  unfold oracle
  simp only
  by_cases h : G.Adj v w
  · rw [if_pos h]
    have hs : (Finset.univ.filter fun x => G.Adj v x).Nonempty := ⟨w, by simpa using h⟩
    rw [dif_pos hs]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show Reply.neighbor ⁻¹' {Reply.neighbor w} = ({w} : Set (Fin n)) by ext; simp,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
    rw [if_pos (by simpa using h)]
    rfl
  · rw [if_neg h]
    split_ifs with hs
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
        show Reply.neighbor ⁻¹' {Reply.neighbor w} = ({w} : Set (Fin n)) by ext; simp,
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
      rw [if_neg (by simpa using h)]
    · simp [PMF.pure_apply]
lemma oracle_isolated_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    oracle G (Query.randomNeighbor v) Reply.isolated = if deg G v = 0 then 1 else 0 := by
  unfold oracle
  simp only
  split_ifs with hs h h
  · exfalso; unfold deg at h; rw [Finset.card_eq_zero] at h
    obtain ⟨x, hx⟩ := hs; rw [h] at hx; simp at hx
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show Reply.neighbor ⁻¹' {Reply.isolated} = (∅ : Set (Fin n)) by ext; simp]
    simp
  · simp [PMF.pure_apply]
  · exfalso; apply h; unfold deg; rw [Finset.card_eq_zero]
    by_contra h'; exact hs (Finset.nonempty_iff_ne_empty.2 (by convert h'))
open Classical in
lemma oracle_edge_apply {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n) :
    oracle G Query.randomEdge (Reply.edge u w) =
      if G.Adj u w then (((orientedEdges G).card : ℝ≥0∞))⁻¹ else 0 := by
  unfold oracle
  simp only
  by_cases h : G.Adj u w
  · rw [if_pos h]
    have hs : ((Finset.univ : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2).Nonempty :=
      ⟨(u, w), by simpa using h⟩
    rw [dif_pos hs]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.edge u w} = ({(u, w)} : Set _)
        by ext ⟨a, b⟩; simp,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
    rw [if_pos (by simpa using h)]
    rfl
  · rw [if_neg h]
    split_ifs with hs
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
        show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.edge u w} = ({(u, w)} : Set _)
          by ext ⟨a, b⟩; simp,
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
      rw [if_neg (by simpa using h)]
    · simp [PMF.pure_apply]
lemma oracle_noEdge_apply {n : ℕ} (G : SimpleGraph (Fin n)) :
    oracle G Query.randomEdge Reply.noEdge = if (edges G).card = 0 then 1 else 0 := by
  have hc := card_orientedEdges G
  unfold oracle
  simp only
  split_ifs with hs h h
  · exfalso
    have : (orientedEdges G).card = 0 := by rw [hc, h]
    rw [Finset.card_eq_zero] at this
    obtain ⟨x, hx⟩ := hs
    have : x ∈ orientedEdges G := by unfold orientedEdges; convert hx
    simp_all
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.noEdge} = (∅ : Set _)
        by ext ⟨a, b⟩; simp]
    simp
  · simp [PMF.pure_apply]
  · exfalso; apply h
    have : (orientedEdges G).card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra h'
      exact hs (by unfold orientedEdges at h'; exact Finset.nonempty_iff_ne_empty.2 (by convert h'))
    omega
lemma oracle_support {n : ℕ} (G : SimpleGraph (Fin n)) (a : Query n) (r : Reply n)
    (hr : r ∈ (oracle G a).support) :
    (∀ u w, r = Reply.edge u w → a = Query.randomEdge ∧ G.Adj u w) ∧
    (∀ w, r = Reply.neighbor w → ∃ v, a = Query.randomNeighbor v ∧ G.Adj v w) ∧
    (r = Reply.isolated → ∃ v, a = Query.randomNeighbor v ∧ ∀ w, ¬ G.Adj v w) ∧
    (r = Reply.noEdge → a = Query.randomEdge ∧ G = ⊥) := by
  classical
  unfold oracle at hr
  cases a with
  | randomEdge =>
    simp only at hr
    split_ifs at hr with hs
    · rw [PMF.support_map, PMF.support_uniformOfFinset] at hr
      obtain ⟨⟨u, w⟩, hm, rfl⟩ := hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm
      refine ⟨fun u' w' he => ?_, fun w' he => ?_, fun he => ?_, fun he => ?_⟩
      · simp only [Reply.edge.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, hm⟩
      · cases he
      · cases he
      · cases he
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨(fun u w he => by cases he), (fun w he => by cases he), (fun he => by cases he),
        fun _ => ⟨rfl, ?_⟩⟩
      ext u w
      simp only [SimpleGraph.bot_adj, iff_false]
      intro h; exact hs ⟨(u, w), by simpa using h⟩
  | randomNeighbor v =>
    simp only at hr
    split_ifs at hr with hs
    · rw [PMF.support_map, PMF.support_uniformOfFinset] at hr
      obtain ⟨w, hm, rfl⟩ := hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm
      refine ⟨(fun u' w' he => by cases he), (fun w' he => ?_), (fun he => by cases he),
        (fun he => by cases he)⟩
      simp only [Reply.neighbor.injEq] at he; subst he; exact ⟨v, rfl, hm⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨(fun u w he => by cases he), (fun w he => by cases he), (fun _ => ⟨v, rfl, ?_⟩),
        (fun he => by cases he)⟩
      intro w h; exact hs ⟨w, by simpa using h⟩
def Disc {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ H ∈ F, Nonempty (Appearance H G)
lemma free_iff_not_disc {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n)) :
    Free F G ↔ ¬ Disc F G := by
  unfold Free Disc
  simp only [not_exists, not_and, not_nonempty_iff]
lemma Disc.mono {n : ℕ} {F : Finset Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (hd : Disc F G) : Disc F G' := by
  obtain ⟨H, hH, ⟨c⟩⟩ := hd
  exact ⟨H, hH, ⟨(SimpleGraph.Copy.ofLE G G' h).comp c⟩⟩
lemma observedEdges_cons {n : ℕ} (x : Query n × Reply n) (t : List (Query n × Reply n)) :
    observedEdges (x :: t) = observedEdges [x] ∪ observedEdges t := by
  ext e
  simp only [observedEdges, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, r, h | h, hx⟩
    · exact Or.inl ⟨a, r, h, hx⟩
    · exact Or.inr ⟨a, r, h, hx⟩
  · rintro (⟨a, r, h, hx⟩ | ⟨a, r, h, hx⟩)
    · exact ⟨a, r, Or.inl h, hx⟩
    · exact ⟨a, r, Or.inr h, hx⟩
lemma observedEdges_append {n : ℕ} (t₁ t₂ : List (Query n × Reply n)) :
    observedEdges (t₁ ++ t₂) = observedEdges t₁ ∪ observedEdges t₂ := by
  ext e
  simp only [observedEdges, List.mem_append, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, r, h | h, hx⟩
    · exact Or.inl ⟨a, r, h, hx⟩
    · exact Or.inr ⟨a, r, h, hx⟩
  · rintro (⟨a, r, h, hx⟩ | ⟨a, r, h, hx⟩)
    · exact ⟨a, r, Or.inl h, hx⟩
    · exact ⟨a, r, Or.inr h, hx⟩
lemma observedGraph_mono {n : ℕ} {t t' : List (Query n × Reply n)}
    (h : observedEdges t ⊆ observedEdges t') : observedGraph t ≤ observedGraph t' :=
  SimpleGraph.fromEdgeSet_mono h
lemma monoEvent_disc {n : ℕ} (F : Finset Pattern) :
    Prog.MonoEvent (fun t : List (Query n × Reply n) => Disc F (observedGraph t)) := by
  intro t₁ t₂ h
  rcases h with h | h
  · exact h.mono (observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_left))
  · exact h.mono (observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_right))
def SuppT {n : ℕ} (G : SimpleGraph (Fin n)) (t : List (Query n × Reply n)) : Prop :=
  ∀ x ∈ t, x.2 ∈ (oracle G x.1).support
lemma observedGraph_le_of_suppT {n : ℕ} (G : SimpleGraph (Fin n))
    (t : List (Query n × Reply n)) (ht : SuppT G t) : observedGraph t ≤ G := by
  intro u w huw
  simp only [observedGraph, SimpleGraph.fromEdgeSet_adj, observedEdges, Set.mem_setOf_eq] at huw
  obtain ⟨⟨a, r, hm, hx⟩, hne⟩ := huw
  have hs := oracle_support G a r (ht _ hm)
  rcases hx with ⟨u', w', rfl, he⟩ | ⟨v, w', rfl, rfl, he⟩
  · have := (hs.1 u' w' rfl).2
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm
  · obtain ⟨v', hv', hadj⟩ := hs.2.1 w' rfl
    cases hv'
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
lemma suppT_of_run {n : ℕ} {α : Type} (G : SimpleGraph (Fin n))
    (p : Prog (Query n) (Reply n) α) :
    ∀ o ∈ (Prog.run (oracle G) p).support, SuppT G o.2 := by
  induction p with
  | ret a =>
    intro o ho
    simp only [Prog.run_ret, PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho; intro x hx; simp at hx
  | ask q k ih =>
    intro o ho
    simp only [Prog.run_ask, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
    obtain ⟨r, hr, o', ho', rfl⟩ := ho
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr
    · exact ih r o' ho' x hx
  | rand B μ k ih =>
    intro o ho
    simp only [Prog.run_rand, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, _, hb⟩ := ho
    exact ih b o hb
lemma suppT_of_tree {n q : ℕ} (G : SimpleGraph (Fin n)) (τ : QueryTree (Query n) (Reply n) q) :
    ∀ o ∈ (executeTree (oracle G) τ).support, SuppT G o.2 := by
  induction τ with
  | stop b =>
    intro o ho
    simp only [executeTree, PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho; intro x hx; simp at hx
  | ask a next ih =>
    intro o ho
    simp only [executeTree, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
    obtain ⟨r, hr, o', ho', rfl⟩ := ho
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr
    · exact ih r o' ho' x hx
theorem observedGraph_le_of_run {n : ℕ} {α : Type} (G : SimpleGraph (Fin n))
    (p : Prog (Query n) (Reply n) α) :
    ∀ o ∈ (Prog.run (oracle G) p).support, observedGraph o.2 ≤ G :=
  fun o ho => observedGraph_le_of_suppT G _ (suppT_of_run G p o ho)
noncomputable def accF {n : ℕ} (F : Finset Pattern) (t : List (Query n × Reply n)) : Bool := by
  classical
  exact decide (¬ Disc F (observedGraph t))
noncomputable def tester {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) : Policy n d :=
  Prog.toPolicy (accF F) p d
noncomputable def discProb {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (G : SimpleGraph (Fin n)) : ℝ≥0∞ :=
  prob (Prog.run (oracle G) p) (fun o => Disc F (observedGraph o.2))
lemma allowedTree_true {n q : ℕ} (t : QueryTree (Query n) (Reply n) q) : AllowedTree true t := by
  induction t with
  | stop b => trivial
  | ask a next ih => exact ⟨fun _ => rfl, ih⟩
theorem tester_valid_gen1 {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) : ValidPolicy true (tester F p d) := fun t _ => allowedTree_true t
theorem tester_valid_rn {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hp : Prog.QueriesIn (fun a => a ≠ Query.randomEdge) p) :
    ValidPolicy false (tester F p d) := by
  intro t ht
  exact Prog.toPolicy_allowed (accF F) p d _ hp t ht (fun {m} t => AllowedTree false t)
    (fun _ => trivial) (fun a next ha hn => ⟨fun h => absurd h ha, hn⟩)
lemma acceptProbability_tester {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) :
    acceptProbability (tester F p d) G =
      (prob (Prog.run (oracle G) p) (fun o => ¬ Disc F (observedGraph o.2))).toReal := by
  unfold acceptProbability WeakGraphOracles.OneSided.run tester
  rw [eventProbability_eq, Prog.executePolicy_toPolicy _ _ _ _ hb, prob_map]
  congr 2
  funext o
  simp [accF]
theorem tester_accept_free {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) (hG : Free F G) :
    acceptProbability (tester F p d) G = 1 := by
  rw [acceptProbability_tester F p d hb G]
  have : prob (Prog.run (oracle G) p) (fun o => ¬ Disc F (observedGraph o.2)) = 1 := by
    unfold prob
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro o ho hd
    exact (free_iff_not_disc F G).1 hG (hd.mono (observedGraph_le_of_run G p o ho))
  rw [this]; rfl
theorem tester_reject {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) :
    1 - acceptProbability (tester F p d) G = (discProb F p G).toReal := by
  rw [acceptProbability_tester F p d hb G, prob_not,
    ENNReal.toReal_sub_of_le (prob_le_one _ _) ENNReal.one_ne_top]
  simp [discProb]
lemma suppT_observed {n : ℕ} (G : SimpleGraph (Fin n)) (t : List (Query n × Reply n))
    (ht : SuppT G t) : SuppT (observedGraph t) t := by
  have hle := observedGraph_le_of_suppT G t ht
  intro x hx
  have hs := oracle_support G x.1 x.2 (ht x hx)
  obtain ⟨a, r⟩ := x
  simp only at hs ⊢
  rw [PMF.mem_support_iff]
  cases r with
  | noEdge =>
    obtain ⟨rfl, hG⟩ := hs.2.2.2 rfl
    subst hG
    have hb : observedGraph t = ⊥ := le_bot_iff.1 hle
    rw [oracle_noEdge_apply, if_pos]
    · exact one_ne_zero
    · rw [hb]
      unfold edges
      simp
  | isolated =>
    obtain ⟨v, rfl, hv⟩ := hs.2.2.1 rfl
    rw [oracle_isolated_apply, if_pos]
    · exact one_ne_zero
    · classical
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw; exact hv w (hle hw)
  | neighbor w =>
    obtain ⟨v, rfl, hv⟩ := hs.2.1 w rfl
    classical
    have hadj : (observedGraph t).Adj v w := by
      simp only [observedGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨_, _, hx, Or.inr ⟨v, w, rfl, rfl, rfl⟩⟩, hv.ne⟩
    rw [oracle_neighbor_apply, if_pos hadj]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  | edge u w =>
    obtain ⟨rfl, hv⟩ := hs.1 u w rfl
    classical
    have hadj : (observedGraph t).Adj u w := by
      simp only [observedGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨_, _, hx, Or.inl ⟨u, w, rfl, rfl⟩⟩, hv.ne⟩
    rw [oracle_edge_apply, if_pos hadj]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
lemma mem_support_tree_of_suppT {n q : ℕ} (G G0 : SimpleGraph (Fin n))
    (τ : QueryTree (Query n) (Reply n) q) :
    ∀ o ∈ (executeTree (oracle G) τ).support, SuppT G0 o.2 →
      o ∈ (executeTree (oracle G0) τ).support := by
  induction τ with
  | stop b =>
    intro o ho _
    simpa [executeTree] using ho
  | ask a next ih =>
    intro o ho h0
    simp only [executeTree, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho ⊢
    obtain ⟨r, _, o', ho', rfl⟩ := ho
    refine ⟨r, h0 (a, r) (by simp), o', ih r o' ho' fun x hx => h0 x (by simp [hx]), rfl⟩
theorem reject_le_disc {n q : ℕ} (F : Finset Pattern) (A : Policy n q)
    (hfree : ∀ G' : SimpleGraph (Fin n), Free F G' → acceptProbability A G' = 1)
    (G : SimpleGraph (Fin n)) :
    1 - acceptProbability A G ≤
      (prob (run A G) (fun out => Disc F (observedGraph out.2))).toReal := by
  unfold acceptProbability
  rw [eventProbability_eq, ← ENNReal.toReal_one,
    ← ENNReal.toReal_sub_of_le (prob_le_one _ _) ENNReal.one_ne_top, ← prob_not]
  refine ENNReal.toReal_mono (prob_ne_top _ _) (prob_mono_support _ ?_)
  intro o ho hrej
  by_contra hnd
  unfold WeakGraphOracles.OneSided.run executePolicy at ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨τ, hτ, ho⟩ := ho
  set G0 := observedGraph o.2
  have hsup : SuppT G o.2 := suppT_of_tree G τ o ho
  have ho0 : o ∈ (executeTree (oracle G0) τ).support :=
    mem_support_tree_of_suppT G G0 τ o ho (suppT_observed G o.2 hsup)
  have hacc := hfree G0 ((free_iff_not_disc F G0).2 hnd)
  unfold acceptProbability at hacc
  rw [eventProbability_eq, ENNReal.toReal_eq_one_iff] at hacc
  unfold prob at hacc
  rw [PMF.toOuterMeasure_apply_eq_one_iff] at hacc
  apply hrej
  apply hacc
  unfold WeakGraphOracles.OneSided.run executePolicy
  rw [PMF.mem_support_bind_iff]
  exact ⟨τ, hτ, ho0⟩
def fakeReply {n : ℕ} : Query n → Reply n
  | Query.randomEdge => Reply.noEdge
  | Query.randomNeighbor _ => Reply.isolated
noncomputable def pretend {n : ℕ} {α : Type} :
    Prog (Query n) (Reply n) α → Prog (Query n) (Reply n) α
  | Prog.ret a => Prog.ret a
  | Prog.ask q k => Prog.rand Bool (PMF.uniformOfFintype Bool) fun b =>
      if b then Prog.ask q (fun r => pretend (k r)) else pretend (k (fakeReply q))
  | Prog.rand B μ k => Prog.rand B μ fun b => pretend (k b)
theorem Prog.Bounded.pretend {n : ℕ} {α : Type} {p : Prog (Query n) (Reply n) α} {d : ℕ}
    (hb : p.Bounded d) : (W8.pretend p).Bounded d := by
  induction hb with
  | ret a d => exact Prog.Bounded.ret a d
  | ask q k d _ ih =>
    refine Prog.Bounded.rand _ _ _ _ fun b => ?_
    cases b
    · exact (ih _).mono (Nat.le_succ d)
    · exact Prog.Bounded.ask q _ d ih
  | rand B μ k d _ ih => exact Prog.Bounded.rand _ _ _ _ ih
theorem Prog.QueriesIn.pretend {n : ℕ} {α : Type} {S : Query n → Prop}
    {p : Prog (Query n) (Reply n) α} (hp : p.QueriesIn S) : (W8.pretend p).QueriesIn S := by
  induction hp with
  | ret a => exact Prog.QueriesIn.ret a
  | ask q k hq _ ih =>
    refine Prog.QueriesIn.rand _ _ _ fun b => ?_
    cases b
    · exact ih _
    · exact Prog.QueriesIn.ask q _ hq ih
  | rand B μ k _ ih => exact Prog.QueriesIn.rand _ _ _ ih
lemma mem_copyEdges {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G)
    (e : Sym2 (Fin n)) :
    e ∈ copyEdges c ↔ ∃ a b, H.graph.Adj a b ∧ e = s(c a, c b) := by
  classical
  unfold copyEdges edges
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨c.toHom.map_adj hab, a, b, hab, rfl⟩
theorem le_deletionDistance {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n))
    (H : Pattern) (hH : H ∈ F) (C : Finset (Appearance H G)) (hC : EdgeDisjoint C) :
    (C.card : ℝ≥0∞) ≤ deletionDistance F G := by
  classical
  unfold deletionDistance
  refine le_iInf fun D => le_iInf fun _ => le_iInf fun hfree => ?_
  have key : ∀ c ∈ C, ∃ e, e ∈ D ∧ e ∈ copyEdges c := by
    intro c hc
    by_contra hno
    push Not at hno
    have hfH := hfree H hH
    refine hfH.false ⟨⟨c, fun {a b} hab => ?_⟩, c.injective⟩
    simp only [delete, SimpleGraph.deleteEdges_adj]
    exact ⟨c.toHom.map_adj hab, fun hmem => hno _ hmem ((mem_copyEdges c _).2 ⟨a, b, hab, rfl⟩)⟩
  choose f hfD hfc using key
  have : C.attach.card ≤ D.card := by
    refine Finset.card_le_card_of_injOn (fun x => f x.1 x.2) (fun x _ => hfD x.1 x.2) ?_
    intro x _ y _ hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hd := hC x.1 x.2 y.1 y.2 hne'
    exact Finset.disjoint_left.1 hd (hfc x.1 x.2) (by simp only at hxy; rw [hxy]; exact hfc y.1 y.2)
  rw [Finset.card_attach] at this
  exact_mod_cast this
theorem deletionDistance_le_card {n : ℕ} (F : Finset Pattern) (k : ℕ)
    (hF : AdmissibleFamily F k) (G : SimpleGraph (Fin n)) :
    deletionDistance F G ≤ (edges G).card := by
  classical
  have hfree : Free F (delete G (edges G)) := by
    intro H hH
    constructor
    intro c
    obtain ⟨e, he⟩ := Finset.card_pos.1 (hF H hH).1.2
    induction e using Sym2.ind with
    | h a b =>
    have hab : H.graph.Adj a b := by
      unfold edges at he; simpa using he
    have := c.toHom.map_adj hab
    simp only [delete, SimpleGraph.deleteEdges_adj] at this
    apply this.2
    rw [Finset.mem_coe]
    unfold edges
    rw [SimpleGraph.mem_edgeFinset]
    exact this.1
  unfold deletionDistance
  exact iInf_le_of_le (edges G) (iInf_le_of_le subset_rfl (iInf_le_of_le hfree le_rfl))
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Comb1
open scoped ENNReal
lemma count_roles (H : Pattern) (hH : 0 < H.order) {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Appearance H G) [DecidablePred (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)] :
    (Finset.univ.filter (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)).card *
      H.order ^ H.order = H.order ^ n := by
  classical
  have : Nonempty (Fin H.order) := ⟨⟨0, hH⟩⟩
  have hinj : Function.Injective c := c.injective
  let e : {ρ : Fin n → Fin H.order // ∀ a, ρ (c a) = a} ≃
      ({v : Fin n // v ∉ Set.range c} → Fin H.order) :=
    { toFun := fun ρ v => ρ.1 v.1
      invFun := fun g => ⟨fun v => if h : v ∈ Set.range c then Function.invFun c v else g ⟨v, h⟩,
        fun a => by
          have : c a ∈ Set.range c := ⟨a, rfl⟩
          simp only [this, dite_true]
          exact Function.leftInverse_invFun hinj a⟩
      left_inv := by
        intro ρ
        apply Subtype.ext
        funext v
        by_cases h : v ∈ Set.range c
        · obtain ⟨a, rfl⟩ := h
          simp only [Set.mem_range_self, dite_true]
          rw [Function.leftInverse_invFun hinj a, ρ.2 a]
        · simp [h]
      right_inv := by
        intro g
        funext v
        simp [v.2] }
  have h1 : (Finset.univ.filter (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)).card =
      H.order ^ (n - H.order) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin]
    have hc : Fintype.card {v // v ∈ Set.range c} = H.order := by
      exact (Fintype.card_congr (Equiv.ofInjective c hinj)).symm.trans (Fintype.card_fin _)
    congr 2
  have hle : H.order ≤ n := by
    have := Fintype.card_le_of_injective c hinj
    simpa using this
  rw [h1, ← pow_add, Nat.sub_add_cancel hle]
theorem _root_.WeakGraphOracles.OneSided.W8.role_pres (H : Pattern) (hH : 0 < H.order) {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Appearance H G)) :
    ∃ C' ⊆ C, RolePreserving C' ∧ (C.card : ℝ) ≤ (H.order : ℝ) ^ H.order * C'.card := by
  classical
  rcases C.eq_empty_or_nonempty with hC | ⟨c0, hc0⟩
  · refine ⟨∅, by simp [hC], ⟨fun _ => ⟨0, hH⟩, by simp⟩, by simp [hC]⟩
  have : Nonempty (Fin H.order) := ⟨⟨0, hH⟩⟩
  let S : (Fin n → Fin H.order) → Finset (Appearance H G) :=
    fun ρ => C.filter (fun c => ∀ a, ρ (c a) = a)
  have hsum : ∑ ρ : Fin n → Fin H.order, H.order ^ H.order * (S ρ).card =
      ∑ _ρ : Fin n → Fin H.order, C.card := by
    have hA : ∑ ρ : Fin n → Fin H.order, (S ρ).card =
        ∑ c ∈ C, (Finset.univ.filter (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)).card := by
      simp only [S, Finset.card_filter]
      exact Finset.sum_comm
    rw [← Finset.mul_sum, hA, Finset.mul_sum]
    have hB : ∀ c ∈ C, H.order ^ H.order *
        (Finset.univ.filter (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)).card =
        H.order ^ n := by
      intro c _
      rw [mul_comm]
      exact count_roles H hH G c
    rw [Finset.sum_congr rfl hB, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Fin n → Fin H.order)))
    Finset.univ_nonempty hsum.ge
  refine ⟨S ρ, Finset.filter_subset _ _, ⟨ρ, fun c hc a => (Finset.mem_filter.1 hc).2 a⟩, ?_⟩
  exact_mod_cast hρ
noncomputable def ce {n : ℕ} {G : SimpleGraph (Fin n)} (x : Σ H : Pattern, Appearance H G) :
    Finset (Sym2 (Fin n)) := copyEdges x.2
lemma copyEdges_subset {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G) :
    copyEdges c ⊆ edges G := by
  classical
  intro e he
  unfold copyEdges at he
  exact (Finset.mem_filter.1 he).1
lemma card_copyEdges_le {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G) :
    (copyEdges c).card ≤ (edges H.graph).card := by
  classical
  have hsub : copyEdges c ⊆ (edges H.graph).image (Sym2.map c) := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := (mem_copyEdges c e).1 he
    refine Finset.mem_image.2 ⟨s(a, b), ?_, by simp⟩
    unfold edges
    simpa using hab
  exact (Finset.card_le_card hsub).trans Finset.card_image_le
lemma copyEdges_nonempty {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G)
    (hH : 0 < (edges H.graph).card) : (copyEdges c).Nonempty := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.1 hH
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.graph.Adj a b := by
      unfold edges at he
      simpa using he
    exact ⟨s(c a, c b), (mem_copyEdges c _).2 ⟨a, b, hab, rfl⟩⟩
def PackOf {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n)) (j : ℕ) : Prop :=
  ∃ D : Finset (Σ H : Pattern, Appearance H G), (∀ x ∈ D, x.1 ∈ F) ∧
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (ce x) (ce y)) ∧ D.card = j
lemma pack_le {n : ℕ} (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k)
    (G : SimpleGraph (Fin n)) (j : ℕ) (hj : PackOf F G j) : j ≤ (edges G).card := by
  classical
  obtain ⟨D, hF', hdis, rfl⟩ := hj
  have h1 : D.card ≤ (D.biUnion ce).card := by
    rw [Finset.card_biUnion (fun x hx y hy hxy => hdis x hx y hy hxy)]
    calc D.card = ∑ _x ∈ D, 1 := by simp
      _ ≤ ∑ x ∈ D, (ce x).card := Finset.sum_le_sum fun x hx =>
          Finset.card_pos.2 (copyEdges_nonempty x.2 (hF x.1 (hF' x hx)).1.2)
  refine h1.trans (Finset.card_le_card ?_)
  intro e he
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 he
  exact copyEdges_subset x.2 hx
theorem _root_.WeakGraphOracles.OneSided.W8.forbidden_copy_packing' (F : Finset Pattern) (k : ℕ)
    (hF : AdmissibleFamily F k)
    {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hfar : EdgeFar F ε G) :
    ∃ H ∈ F, ∃ C : Finset (Appearance H G), EdgeDisjoint C ∧
      ε * (edges G).card / ((F.card : ℝ) * k) ≤ (C.card : ℝ) := by
  classical
  set m := Nat.findGreatest (PackOf F G) (edges G).card with hm
  have hP0 : PackOf F G 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨D, hDF, hDdis, hDcard⟩ : PackOf F G m := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ¬ PackOf F G (m + 1) := by
    intro h
    have hle := pack_le F k hF G _ h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hle h
  set Del := D.biUnion ce with hDel
  have hDelsub : Del ⊆ edges G := by
    intro e he
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 he
    exact copyEdges_subset x.2 hx
  have hfree : Free F (delete G Del) := by
    intro H hH
    refine ⟨fun c => ?_⟩
    have hle : delete G Del ≤ G := by
      unfold delete
      exact SimpleGraph.deleteEdges_le _
    let c' : Appearance H G := (SimpleGraph.Copy.ofLE _ _ hle).comp c
    have hc'disj : Disjoint (copyEdges c') Del := by
      rw [Finset.disjoint_left]
      intro e he hd
      obtain ⟨a, b, hab, rfl⟩ := (mem_copyEdges c' e).1 he
      have hadj := c.toHom.map_adj hab
      unfold delete at hadj
      rw [SimpleGraph.deleteEdges_adj] at hadj
      exact hadj.2 hd
    have hnotin : (⟨H, c'⟩ : Σ H : Pattern, Appearance H G) ∉ D := by
      intro hin
      obtain ⟨e, he⟩ := copyEdges_nonempty c' (hF H hH).1.2
      have : e ∈ Del := Finset.mem_biUnion.2 ⟨_, hin, he⟩
      exact Finset.disjoint_left.1 hc'disj he this
    apply hmax
    refine ⟨insert ⟨H, c'⟩ D, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hH
      · exact hDF x hx
    · have key : ∀ y ∈ D, Disjoint (ce (⟨H, c'⟩ : Σ H : Pattern, Appearance H G)) (ce y) := by
        intro y hy
        refine Finset.disjoint_of_subset_right ?_ hc'disj
        intro e he
        exact Finset.mem_biUnion.2 ⟨y, hy, he⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd rfl hxy
      · exact key y hy
      · exact (key x hx).symm
      · exact hDdis x hx y hy hxy
    · rw [Finset.card_insert_of_notMem hnotin, hDcard]
  have hd : deletionDistance F G ≤ (Del.card : ℝ≥0∞) :=
    (iInf_le _ Del).trans ((iInf_le _ hDelsub).trans (iInf_le _ hfree))
  have hDelcard : Del.card ≤ k * m := by
    calc Del.card ≤ ∑ x ∈ D, (ce x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ D, k := Finset.sum_le_sum fun x hx =>
          (card_copyEdges_le x.2).trans (hF x.1 (hDF x hx)).2
      _ = k * m := by rw [Finset.sum_const, hDcard, smul_eq_mul, mul_comm]
  have hlt : ε * (edges G).card < (k * m : ℝ) := by
    have h1 : ENNReal.ofReal (ε * (edges G).card) < ENNReal.ofReal ((k * m : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
      calc ENNReal.ofReal (ε * (edges G).card) < deletionDistance F G := hfar
        _ ≤ (Del.card : ℝ≥0∞) := hd
        _ ≤ ((k * m : ℕ) : ℝ≥0∞) := by exact_mod_cast hDelcard
    have := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    exact_mod_cast this
  have hnonneg : 0 ≤ ε * (edges G).card := by positivity
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hlt; simp at hlt; linarith
    · exact h
  obtain ⟨x0, hx0⟩ : D.Nonempty := by
    rw [← Finset.card_pos, hDcard]; exact hmpos
  have hFne : F.Nonempty := ⟨x0.1, hDF x0 hx0⟩
  let cnt : Pattern → ℕ := fun H => (D.filter (fun x => x.1 = H)).card
  have hsumcnt : ∑ H ∈ F, cnt H = m := by
    rw [← hDcard]
    exact (Finset.card_eq_sum_card_fiberwise (fun x hx => hDF x hx)).symm
  have hFcard : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  obtain ⟨H, hHF, hHcnt⟩ := Finset.exists_le_of_sum_le hFne
    (f := fun _ => (m : ℝ) / F.card) (g := fun H => (cnt H : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      have : (∑ H ∈ F, (cnt H : ℝ)) = m := by exact_mod_cast hsumcnt
      rw [this]
      field_simp
      rfl)
  let mk : Appearance H G → Σ H : Pattern, Appearance H G := fun c => ⟨H, c⟩
  have hinj : Set.InjOn mk (mk ⁻¹' (↑D : Set (Σ H : Pattern, Appearance H G))) := by
    intro a _ b _ hab
    simpa [mk] using hab
  refine ⟨H, hHF, D.preimage mk hinj, ?_, ?_⟩
  · intro c hc d hd hcd
    have hc' := Finset.mem_preimage.1 hc
    have hd' := Finset.mem_preimage.1 hd
    exact hDdis _ hc' _ hd' (fun h => hcd (by simpa [mk] using h))
  · have hcard : (D.preimage mk hinj).card = cnt H := by
      rw [Finset.card_preimage]
      refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
      constructor
      · rintro ⟨y, rfl⟩; rfl
      · intro h; obtain ⟨a, b⟩ := x; simp only at h; subst h; exact ⟨b, rfl⟩
    rw [hcard]
    refine le_trans ?_ hHcnt
    show ε * (edges G).card / ((F.card : ℝ) * k) ≤ (m : ℝ) / F.card
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]; positivity
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_le_div_iff₀ (by positivity) hFcard]
      have : ε * (edges G).card * F.card ≤ (k * m : ℝ) * F.card :=
        mul_le_mul_of_nonneg_right hlt.le hFcard.le
      nlinarith
theorem role_preserving_subcollection (H : Pattern) (hH : EligiblePattern H)
    {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hfar : EdgeFar {H} ε G) (C : Finset (Appearance H G))
    (hdis : EdgeDisjoint C)
    (hsize : ε * (edges G).card / (edges H.graph).card ≤ (C.card : ℝ)) :
    ∃ C' : Finset (Appearance H G), C' ⊆ C ∧ EdgeDisjoint C' ∧
      RolePreserving C' ∧
      ε * (edges G).card /
        (2 * (edges H.graph).card * (H.order : ℝ) ^ H.order) ≤ (C'.card : ℝ) := by
  have hord : 0 < H.order := by
    obtain ⟨v⟩ := hH.1.nonempty
    exact Fin.pos v
  obtain ⟨C', hsub, hrp, hcard⟩ := role_pres H hord G C
  refine ⟨C', hsub, fun c hc d hd hcd => hdis c (hsub hc) d (hsub hd) hcd, hrp, ?_⟩
  have he : (0 : ℝ) < (edges H.graph).card := by exact_mod_cast hH.2
  have hr : (0 : ℝ) < (H.order : ℝ) ^ H.order := by positivity
  have hx : 0 ≤ ε * (edges G).card := by positivity
  set e : ℝ := ((edges H.graph).card : ℝ)
  set R : ℝ := (H.order : ℝ) ^ H.order
  rw [div_le_iff₀ (by positivity)]
  have h1 : ε * (edges G).card ≤ C.card * e := by
    rwa [div_le_iff₀ he] at hsize
  have h2 : (C.card : ℝ) * e ≤ R * C'.card * e := mul_le_mul_of_nonneg_right hcard he.le
  nlinarith
end Comb1
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Comb2
lemma mem_edges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ edges G ↔ e ∈ G.edgeSet := by
  unfold edges
  simp [SimpleGraph.mem_edgeFinset]
open Classical in
noncomputable def edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  (edges G).filter (fun e => ∀ x ∈ e, x ∈ S)
open Classical in
lemma edgesIn_erase_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    (edgesIn G S).card ≤ (edgesIn G (S.erase v)).card + (S.filter (G.Adj v)).card := by
  have hsub : edgesIn G S ⊆ edgesIn G (S.erase v) ∪ (S.filter (G.Adj v)).image (fun w => s(v, w)) := by
    intro e he
    unfold edgesIn at he ⊢
    rw [Finset.mem_filter] at he
    obtain ⟨he1, he2⟩ := he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    induction e using Sym2.ind with
    | h a b =>
      have hadj : G.Adj a b := by rw [mem_edges] at he1; exact he1
      have ha : a ∈ S := he2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := he2 b (Sym2.mem_mk_right a b)
      by_cases hav : a = v
      · subst hav
        right
        exact ⟨b, Finset.mem_filter.2 ⟨hb, hadj⟩, rfl⟩
      · by_cases hbv : b = v
        · subst hbv
          right
          exact ⟨a, Finset.mem_filter.2 ⟨ha, hadj.symm⟩, Sym2.eq_swap⟩
        · left
          refine ⟨he1, ?_⟩
          intro x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_erase.2 ⟨hav, ha⟩
          · exact Finset.mem_erase.2 ⟨hbv, hb⟩
  calc (edgesIn G S).card ≤ (edgesIn G (S.erase v) ∪ (S.filter (G.Adj v)).image (fun w => s(v, w))).card :=
        Finset.card_le_card hsub
    _ ≤ (edgesIn G (S.erase v)).card + ((S.filter (G.Adj v)).image (fun w => s(v, w))).card :=
        Finset.card_union_le _ _
    _ ≤ _ := by gcongr; exact Finset.card_image_le
open Classical in
lemma ncard_nbr_inter {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    (G.neighborSet v ∩ (S : Set (Fin n))).ncard = (S.filter (G.Adj v)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborSet, and_comm]
lemma edgesIn_empty {n : ℕ} (G : SimpleGraph (Fin n)) : edgesIn G ∅ = ∅ := by
  unfold edgesIn
  apply Finset.filter_false_of_mem
  intro e _ h
  induction e using Sym2.ind with
  | h a b => exact absurd (h a (Sym2.mem_mk_left a b)) (Finset.notMem_empty a)
lemma edgesIn_le_degenerate {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ)
    (hG : HadwigerConj.IsDegenerate G h) :
    ∀ S : Finset (Fin n), (edgesIn G S).card ≤ h * S.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    classical
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst hS; simp [edgesIn_empty]
    · obtain ⟨v, hv, hdeg⟩ := hG (S : Set (Fin n)) (by exact_mod_cast hS)
      have hvS : v ∈ S := by exact_mod_cast hv
      rw [ncard_nbr_inter] at hdeg
      have h1 := edgesIn_erase_le G S v
      have h2 := ih (S.erase v) (Finset.erase_ssubset hvS)
      have h3 : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
      calc (edgesIn G S).card ≤ h * (S.erase v).card + h := by omega
        _ = h * S.card := by rw [← h3]; ring
theorem _root_.WeakGraphOracles.OneSided.W8.degenerate_card_edges {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ)
    (hG : HadwigerConj.IsDegenerate G h) (S : Finset (Fin n))
    (hS : ∀ v w, G.Adj v w → v ∈ S) : (edges G).card ≤ h * S.card := by
  have : edges G ⊆ edgesIn G S := by
    intro e he
    unfold edgesIn
    rw [Finset.mem_filter]
    refine ⟨he, ?_⟩
    rw [mem_edges] at he
    induction e using Sym2.ind with
    | h a b =>
      intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hS _ _ he
      · exact hS _ _ he.symm
  exact (Finset.card_le_card this).trans (edgesIn_le_degenerate G h hG S)
theorem _root_.WeakGraphOracles.OneSided.W8.semi_bipartite_degeneracy' {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ)
    (hsemi : SemiBipartite G h) :
    HadwigerConj.IsDegenerate G h ∧ (edges G).card ≤ h * n := by
  have hdeg : HadwigerConj.IsDegenerate G h := by
    intro S hS
    by_cases hl : ∃ v ∈ S, ¬ Heavy G h v
    · obtain ⟨v, hv, hlight⟩ := hl
      refine ⟨v, hv, ?_⟩
      unfold Heavy at hlight
      have : (G.neighborSet v ∩ S).ncard ≤ (G.neighborSet v).ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      omega
    · push Not at hl
      obtain ⟨v, hv⟩ := hS
      refine ⟨v, hv, ?_⟩
      have : G.neighborSet v ∩ S = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hvw hw
        exact hsemi v w hvw ⟨hl v hv, hl w hw⟩
      rw [this, Set.ncard_empty]
      exact Nat.zero_le _
  refine ⟨hdeg, ?_⟩
  have := degenerate_card_edges G h hdeg Finset.univ (fun _ _ _ => Finset.mem_univ _)
  simpa using this
lemma embed_tree {n : ℕ} (G' : SimpleGraph (Fin n)) (S : Set (Fin n)) (k : ℕ) (hS : S.Nonempty)
    (hdeg : ∀ x ∈ S, k ≤ (G'.neighborSet x ∩ S).ncard) :
    ∀ (m : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), Fintype.card V = m → T.IsTree →
      m ≤ k + 1 → ∃ f : V → Fin n, Function.Injective f ∧ (∀ x, f x ∈ S) ∧
        ∀ a b, T.Adj a b → G'.Adj (f a) (f b) := by
  intro m
  induction m with
  | zero =>
    intro V _ T hc hT _
    have := Fintype.card_pos_iff.2 hT.connected.nonempty
    omega
  | succ m ih =>
    intro V _ T hc hT hm
    classical
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      obtain ⟨s, hs⟩ := hS
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      refine ⟨fun _ => s, fun a b _ => Subsingleton.elim a b, fun _ => hs, fun a b hab => ?_⟩
      exact absurd (Subsingleton.elim a b) hab.ne
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hvu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hv
      have hT' : (T.induce ({v}ᶜ : Set V)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
      have hc' : Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} = m := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]; rfl
      obtain ⟨f', hinj, hS', hadj'⟩ := ih {x : V // x ∈ ({v}ᶜ : Set V)} (T.induce ({v}ᶜ : Set V))
        hc' hT' (by omega)
      have huv : u ≠ v := hvu.ne.symm
      let u' : {x : V // x ∈ ({v}ᶜ : Set V)} := ⟨u, huv⟩
      have hex : ∃ w, G'.Adj (f' u') w ∧ w ∈ S ∧ ∀ y, f' y ≠ w := by
        by_contra hcon
        push Not at hcon
        let A := (Finset.univ.filter fun w => G'.Adj (f' u') w ∧ w ∈ S)
        have hA : k ≤ A.card := by
          have h1 := hdeg (f' u') (hS' u')
          have h2 : G'.neighborSet (f' u') ∩ S = (A : Set (Fin n)) := by
            ext x; simp [A, SimpleGraph.mem_neighborSet]
          rw [h2, Set.ncard_coe_finset] at h1
          exact h1
        have hsub : A ⊆ (Finset.univ.image f').erase (f' u') := by
          intro w hw
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨y, hy⟩ := hcon w hw.1 hw.2
          rw [Finset.mem_erase]
          refine ⟨fun h => ?_, Finset.mem_image.2 ⟨y, Finset.mem_univ _, hy⟩⟩
          rw [h] at hw
          exact hw.1.ne rfl
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.card_image_of_injective _ hinj, Finset.card_univ, hc'] at this
        omega
      obtain ⟨w, hw1, hw2, hw3⟩ := hex
      refine ⟨fun x => if h : x = v then w else f' ⟨x, h⟩, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v
        · rw [ha, hb]
        · simp only [ha, hb, dite_true, dite_false] at hab
          exact absurd hab.symm (hw3 _)
        · simp only [ha, hb, dite_true, dite_false] at hab
          exact absurd hab (hw3 _)
        · simp only [ha, hb, dite_false] at hab
          have := hinj hab
          exact congrArg Subtype.val this
      · intro x
        by_cases hx : x = v
        · simp only [hx, dite_true]; exact hw2
        · simp only [hx, dite_false]; exact hS' _
      · intro a b hab
        by_cases ha : a = v
        · have hb : b = u := huniq b (ha ▸ hab)
          have hbv : b ≠ v := hb ▸ huv
          simp only [ha, hbv, dite_true, dite_false]
          have : (⟨b, hbv⟩ : {x : V // x ∈ ({v}ᶜ : Set V)}) = u' := Subtype.ext hb
          rw [this]
          exact hw1.symm
        · by_cases hb : b = v
          · have ha' : a = u := huniq a (hb ▸ hab.symm)
            simp only [ha, hb, dite_true, dite_false]
            have : (⟨a, ha⟩ : {x : V // x ∈ ({v}ᶜ : Set V)}) = u' := Subtype.ext ha'
            rw [this]
            exact hw1
          · simp only [ha, hb, dite_false]
            exact hadj' ⟨a, ha⟩ ⟨b, hb⟩ hab
lemma copyEdges_card_le {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance T G) :
    (copyEdges c).card ≤ (edges T.graph).card := by
  classical
  have : copyEdges c ⊆ (edges T.graph).image (Sym2.map c) := by
    intro e he
    rw [mem_copyEdges] at he
    obtain ⟨a, b, hab, rfl⟩ := he
    rw [Finset.mem_image]
    exact ⟨s(a, b), (mem_edges _ _).2 hab, rfl⟩
  exact (Finset.card_le_card this).trans Finset.card_image_le
lemma copyEdges_nonempty {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)}
    (hk1 : 1 ≤ (edges T.graph).card) (c : Appearance T G) : (copyEdges c).Nonempty := by
  obtain ⟨e, he⟩ := Finset.card_pos.1 hk1
  rw [mem_edges] at he
  induction e using Sym2.ind with
  | h a b => exact ⟨s(c a, c b), (mem_copyEdges c _).2 ⟨a, b, he, rfl⟩⟩
lemma extend (T : Pattern) (hT : T.graph.IsTree) (k : ℕ)
    (hk : (edges T.graph).card ≤ k) {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hU : ∀ v w, G.Adj v w → v ∈ U) (hdense : 2 * k * U.card ≤ (edges G).card)
    (C : Finset (Appearance T G)) (hC : 2 * k * C.card < (edges G).card) :
    ∃ c : Appearance T G, ∀ d ∈ C, Disjoint (copyEdges c) (copyEdges d) := by
  classical
  set D := C.biUnion copyEdges with hDdef
  have hD : D.card ≤ k * C.card := by
    refine Finset.card_biUnion_le.trans ?_
    have := Finset.sum_le_card_nsmul C (fun d => (copyEdges d).card) k
      (fun d _ => (copyEdges_card_le d).trans hk)
    simpa [mul_comm] using this
  set G' := G.deleteEdges (D : Set (Sym2 (Fin n))) with hG'
  have hmemG' : ∀ e, e ∈ G'.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ D := by
    intro e
    rw [hG', SimpleGraph.edgeSet_deleteEdges]
    simp
  have hE' : (edges G).card ≤ (edges G').card + D.card := by
    have : edges G ⊆ edges G' ∪ D := by
      intro e he
      rw [Finset.mem_union]
      by_cases heD : e ∈ D
      · exact Or.inr heD
      · left
        rw [mem_edges, hmemG']
        exact ⟨(mem_edges _ _).1 he, heD⟩
    exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hcore : ∃ S : Set (Fin n), S.Nonempty ∧ ∀ x ∈ S, k ≤ (G'.neighborSet x ∩ S).ncard := by
    by_contra hno
    push Not at hno
    have hdg : HadwigerConj.IsDegenerate G' k := by
      intro S hS
      obtain ⟨x, hx, h⟩ := hno S hS
      exact ⟨x, hx, h.le⟩
    have h5 := degenerate_card_edges G' k hdg U (fun v w h => hU v w h.1)
    have e1 : 2 * k * C.card = 2 * (k * C.card) := by ring
    have e2 : 2 * k * U.card = 2 * (k * U.card) := by ring
    rw [e1] at hC
    rw [e2] at hdense
    omega
  obtain ⟨S, hSne, hSdeg⟩ := hcore
  have horder : T.order ≤ k + 1 := by
    have := hT.card_edgeFinset
    unfold edges at hk
    simp only [Fintype.card_fin] at this
    convert (show (T.graph.edgeFinset).card + 1 ≤ k + 1 by
      have : (T.graph.edgeFinset).card ≤ k := by convert hk
      omega) using 1
    omega
  obtain ⟨f, hinj, -, hadj⟩ := embed_tree G' S k hSne hSdeg T.order (Fin T.order) T.graph
    (Fintype.card_fin _) hT horder
  let c' : SimpleGraph.Copy T.graph G' := ⟨⟨f, fun {a b} h => hadj a b h⟩, hinj⟩
  let c : Appearance T G := (SimpleGraph.Copy.ofLE G' G (fun _ _ h => h.1)).comp c'
  refine ⟨c, fun d hd => Finset.disjoint_left.2 fun e he hed => ?_⟩
  rw [mem_copyEdges] at he
  obtain ⟨a, b, hab, rfl⟩ := he
  have hG'ab : G'.Adj (f a) (f b) := hadj a b hab
  have hmem : s(f a, f b) ∈ G'.edgeSet := hG'ab
  have hD' : s(c a, c b) ∈ D := Finset.mem_biUnion.2 ⟨d, hd, hed⟩
  exact ((hmemG' _).1 hmem).2 hD'
theorem _root_.WeakGraphOracles.OneSided.W8.tree_packing (T : Pattern) (hT : T.graph.IsTree) (k : ℕ) (hk1 : 1 ≤ (edges T.graph).card)
    (hk : (edges T.graph).card ≤ k) {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hU : ∀ v w, G.Adj v w → v ∈ U) (hdense : 2 * k * U.card ≤ (edges G).card) :
    ∃ C : Finset (Appearance T G), EdgeDisjoint C ∧ ((edges G).card : ℝ) ≤ 2 * k * C.card := by
  classical
  have key : ∀ j : ℕ, ∃ C : Finset (Appearance T G), EdgeDisjoint C ∧
      (C.card = j ∨ (edges G).card ≤ 2 * k * C.card) := by
    intro j
    induction j with
    | zero => exact ⟨∅, by simp [EdgeDisjoint], Or.inl rfl⟩
    | succ j ih =>
      obtain ⟨C, hCd, hC⟩ := ih
      by_cases hbig : (edges G).card ≤ 2 * k * C.card
      · exact ⟨C, hCd, Or.inr hbig⟩
      · have hcj : C.card = j := hC.resolve_right hbig
        obtain ⟨c, hc⟩ := extend T hT k hk G U hU hdense C (not_le.1 hbig)
        have hcC : c ∉ C := by
          intro h
          have h1 := hc c h
          obtain ⟨e, he⟩ := copyEdges_nonempty hk1 c
          exact Finset.disjoint_left.1 h1 he he
        refine ⟨insert c C, ?_, Or.inl (by rw [Finset.card_insert_of_notMem hcC, hcj])⟩
        intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hc y hy
        · exact (hc x hx).symm
        · exact hCd x hx y hy hxy
  obtain ⟨C, hCd, hC⟩ := key (edges G).card
  refine ⟨C, hCd, ?_⟩
  have hk0 : 1 ≤ k := hk1.trans hk
  have : (edges G).card ≤ 2 * k * C.card := by
    rcases hC with h | h
    · rw [h]; nlinarith
    · exact h
  exact_mod_cast this
end Comb2
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Transfer
open scoped ENNReal
lemma key (a : ℝ) (ha : 0 ≤ a) (m m2 : ℕ) (hm : 0 < m) (hm2 : 0 < m2)
    (h : a * m ≤ m2) :
    ENNReal.ofReal (a / 2) * (m2 : ℝ≥0∞)⁻¹ ≤ 2⁻¹ * (m : ℝ≥0∞)⁻¹ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm2' : (0:ℝ) < m2 := by exact_mod_cast hm2
  rw [← ENNReal.ofReal_natCast m2, ← ENNReal.ofReal_natCast m,
    ← ENNReal.ofReal_inv_of_pos hm', ← ENNReal.ofReal_inv_of_pos hm2',
    ← ENNReal.ofReal_mul (by positivity)]
  have h2 : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, mul_comm (2⁻¹ : ℝ)]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  rw [mul_assoc, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), mul_one]
  rw [mul_inv_le_iff₀ hm2', inv_mul_eq_div, le_div_iff₀ hm']
  linarith
lemma c_le_half (a : ℝ) (ha1 : a ≤ 1) : ENNReal.ofReal (a / 2) ≤ 2⁻¹ := by
  have h2 : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [h2]; apply ENNReal.ofReal_le_ofReal; linarith
lemma c_le_one (a : ℝ) (ha1 : a ≤ 1) : ENNReal.ofReal (a / 2) ≤ 1 :=
  (c_le_half a ha1).trans (by norm_num)
lemma obs_fake {n : ℕ} (q : Query n) : observedEdges [(q, fakeReply q)] = ∅ := by
  cases q <;> ext e <;> simp [observedEdges, fakeReply]
lemma pmf_eq_pure_of_one {X : Type} (μ : PMF X) (x : X) (h : μ x = 1) : μ = PMF.pure x := by
  have hs := (PMF.apply_eq_one_iff μ x).1 h
  ext y
  rw [PMF.pure_apply]
  by_cases hy : y = x
  · subst hy; simp [h]
  · rw [if_neg hy]
    have : y ∉ μ.support := by rw [hs]; simpa using hy
    simpa [PMF.mem_support_iff] using this
lemma prob_run_ask {n : ℕ} {α : Type} (K : Query n → PMF (Reply n)) (q : Query n)
    (k : Reply n → Prog (Query n) (Reply n) α) (S : Set (Sym2 (Fin n)))
    (Ev : Set (Sym2 (Fin n)) → Prop) :
    prob (Prog.run K (Prog.ask q k)) (fun o => Ev (S ∪ observedEdges o.2)) =
      ∑' r, K q r * prob (Prog.run K (k r))
        (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2)) := by
  rw [Prog.run_ask, prob_bind]
  congr 1; funext r; congr 1
  rw [prob_map]
  congr 1; funext o
  rw [observedEdges_cons, Set.union_assoc]
lemma prob_pretend_ask {n : ℕ} {α : Type} (K : Query n → PMF (Reply n)) (q : Query n)
    (k : Reply n → Prog (Query n) (Reply n) α) (E : α × List (Query n × Reply n) → Prop) :
    prob (Prog.run K (pretend (Prog.ask q k))) E =
      2⁻¹ * prob (Prog.run K (Prog.ask q (fun r => pretend (k r)))) E +
      2⁻¹ * prob (Prog.run K (pretend (k (fakeReply q)))) E := by
  rw [show pretend (Prog.ask q k) = Prog.rand Bool (PMF.uniformOfFintype Bool) (fun b =>
      if b then Prog.ask q (fun r => pretend (k r)) else pretend (k (fakeReply q))) from rfl]
  rw [Prog.run_rand, prob_bind, tsum_fintype, Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply]
lemma good_or_bad {n : ℕ} (G G2 : SimpleGraph (Fin n)) (hle : G2 ≤ G) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdeg : ∀ v, 0 < deg G2 v → a * deg G v ≤ deg G2 v)
    (hE : a * (edges G).card ≤ (edges G2).card) (q : Query n) :
    (∀ r, ENNReal.ofReal (a / 2) * oracle G2 q r ≤ 2⁻¹ * oracle G q r) ∨
      oracle G2 q = PMF.pure (fakeReply q) := by
  cases q with
  | randomEdge =>
    by_cases h0 : (edges G2).card = 0
    · right
      apply pmf_eq_pure_of_one
      show oracle G2 _ Reply.noEdge = 1
      rw [oracle_noEdge_apply, if_pos h0]
    · left
      intro r
      by_cases hr : oracle G2 Query.randomEdge r = 0
      · rw [hr, mul_zero]; exact bot_le
      have hsupp : r ∈ (oracle G2 Query.randomEdge).support := by
        simpa [PMF.mem_support_iff] using hr
      obtain ⟨h1, h2, h3, h4⟩ := oracle_support G2 _ r hsupp
      cases r with
      | noEdge =>
        exfalso; apply h0
        have := (h4 rfl).2
        subst this
        classical
        simp [edges]
      | isolated => obtain ⟨v, hv, -⟩ := h3 rfl; cases hv
      | neighbor w => obtain ⟨v, hv, -⟩ := h2 w rfl; cases hv
      | edge u w =>
        have hadj := (h1 u w rfl).2
        have hadjG : G.Adj u w := hle hadj
        rw [oracle_edge_apply, oracle_edge_apply, if_pos hadj, if_pos hadjG]
        have hpos : ∀ (H : SimpleGraph (Fin n)), H.Adj u w → 0 < (orientedEdges H).card := by
          intro H hH
          classical
          apply Finset.card_pos.2
          refine ⟨(u, w), ?_⟩
          simp [orientedEdges, hH]
        apply key a ha0.le _ _ (hpos G hadjG) (hpos G2 hadj)
        rw [card_orientedEdges, card_orientedEdges]
        push_cast
        nlinarith
  | randomNeighbor v =>
    by_cases h0 : deg G2 v = 0
    · right
      apply pmf_eq_pure_of_one
      show oracle G2 _ Reply.isolated = 1
      rw [oracle_isolated_apply, if_pos h0]
    · left
      intro r
      by_cases hr : oracle G2 (Query.randomNeighbor v) r = 0
      · rw [hr, mul_zero]; exact bot_le
      have hsupp : r ∈ (oracle G2 (Query.randomNeighbor v)).support := by
        simpa [PMF.mem_support_iff] using hr
      obtain ⟨h1, h2, h3, h4⟩ := oracle_support G2 _ r hsupp
      cases r with
      | noEdge => cases (h4 rfl).1
      | isolated =>
        exfalso; apply h0
        obtain ⟨v', hv', hno⟩ := h3 rfl
        cases hv'
        classical
        unfold deg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _; exact hno w
      | edge u w => cases (h1 u w rfl).1
      | neighbor w =>
        obtain ⟨v', hv', hadj⟩ := h2 w rfl
        cases hv'
        have hadjG : G.Adj v w := hle hadj
        rw [oracle_neighbor_apply, oracle_neighbor_apply, if_pos hadj, if_pos hadjG]
        have hdpos : ∀ (H : SimpleGraph (Fin n)), H.Adj v w → 0 < deg H v := by
          intro H hH
          classical
          unfold deg
          apply Finset.card_pos.2
          exact ⟨w, by simp [hH]⟩
        exact key a ha0.le _ _ (hdpos G hadjG) (hdpos G2 hadj) (hdeg v (hdpos G2 hadj))
theorem transfer_gen {n : ℕ} {α : Type} (G G2 : SimpleGraph (Fin n)) (hle : G2 ≤ G) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdeg : ∀ v, 0 < deg G2 v → a * deg G v ≤ deg G2 v)
    (hE : a * (edges G).card ≤ (edges G2).card)
    (p : Prog (Query n) (Reply n) α) (d : ℕ) (hb : p.Bounded d)
    (Ev : Set (Sym2 (Fin n)) → Prop) :
    ∀ S : Set (Sym2 (Fin n)),
    ENNReal.ofReal (a / 2) ^ d *
        prob (Prog.run (oracle G2) p) (fun o => Ev (S ∪ observedEdges o.2)) ≤
      prob (Prog.run (oracle G) (pretend p)) (fun o => Ev (S ∪ observedEdges o.2)) := by
  set c := ENNReal.ofReal (a / 2) with hc
  have hc1 : c ≤ 1 := c_le_one a ha1
  have hch : c ≤ 2⁻¹ := c_le_half a ha1
  induction hb with
  | ret x d =>
    intro S
    rw [show pretend (Prog.ret x : Prog (Query n) (Reply n) α) = Prog.ret x from rfl]
    rw [Prog.run_ret, Prog.run_ret]
    calc c ^ d * _ ≤ 1 * _ := by gcongr; exact pow_le_one₀ bot_le hc1
      _ = _ := one_mul _
  | rand B μ k d _ ih =>
    intro S
    rw [show pretend (Prog.rand B μ k) = Prog.rand B μ (fun b => pretend (k b)) from rfl]
    rw [Prog.run_rand, Prog.run_rand, prob_bind, prob_bind, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b => ?_
    rw [mul_left_comm]
    gcongr
    exact ih b S
  | ask q k d _ ih =>
    intro S
    rw [prob_pretend_ask, prob_run_ask, prob_run_ask]
    rcases good_or_bad G G2 hle a ha0 ha1 hdeg hE q with hgood | hbad
    · calc c ^ (d + 1) * ∑' r, oracle G2 q r * prob (Prog.run (oracle G2) (k r))
              (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2))
            = ∑' r, (c * oracle G2 q r) * (c ^ d * prob (Prog.run (oracle G2) (k r))
              (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2))) := by
              rw [← ENNReal.tsum_mul_left]; congr 1; funext r; ring
          _ ≤ ∑' r, (2⁻¹ * oracle G q r) * prob (Prog.run (oracle G) (pretend (k r)))
              (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2)) := by
              refine ENNReal.tsum_le_tsum fun r => ?_
              exact mul_le_mul' (hgood r) (ih r _)
          _ = 2⁻¹ * ∑' r, oracle G q r * prob (Prog.run (oracle G) (pretend (k r)))
              (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2)) := by
              rw [← ENNReal.tsum_mul_left]; congr 1; funext r; ring
          _ ≤ _ := le_self_add
    · rw [hbad]
      simp only [PMF.pure_apply]
      rw [tsum_eq_single (fakeReply q) (fun r hr => by rw [if_neg hr, zero_mul]), if_pos rfl,
        one_mul, obs_fake, Set.union_empty]
      calc c ^ (d + 1) * prob (Prog.run (oracle G2) (k (fakeReply q)))
              (fun o => Ev (S ∪ observedEdges o.2))
            = c * (c ^ d * prob (Prog.run (oracle G2) (k (fakeReply q)))
              (fun o => Ev (S ∪ observedEdges o.2))) := by ring
          _ ≤ 2⁻¹ * prob (Prog.run (oracle G) (pretend (k (fakeReply q))))
              (fun o => Ev (S ∪ observedEdges o.2)) := by
              gcongr
              exact ih _ S
          _ ≤ _ := le_add_self
theorem _root_.WeakGraphOracles.OneSided.W8.transfer {n : ℕ} {α : Type} (G G2 : SimpleGraph (Fin n)) (hle : G2 ≤ G) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdeg : ∀ v, 0 < deg G2 v → a * deg G v ≤ deg G2 v)
    (hE : a * (edges G).card ≤ (edges G2).card)
    (p : Prog (Query n) (Reply n) α) (d : ℕ) (hb : p.Bounded d)
    (Ev : Set (Sym2 (Fin n)) → Prop) :
    ENNReal.ofReal ((a / 2) ^ d) * prob (Prog.run (oracle G2) p) (fun o => Ev (observedEdges o.2)) ≤
      prob (Prog.run (oracle G) (pretend p)) (fun o => Ev (observedEdges o.2)) := by
  have h := transfer_gen G G2 hle a ha0 ha1 hdeg hE p d hb Ev ∅
  simp only [Set.empty_union] at h
  rwa [ENNReal.ofReal_pow (by positivity)]
section Clean
open Classical
lemma deg_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = (Finset.univ.filter fun w => G.Adj v w).card := by
  unfold deg; congr
lemma deg_mono {n : ℕ} {G1 G2 : SimpleGraph (Fin n)} (h : G1 ≤ G2) (v : Fin n) :
    deg G1 v ≤ deg G2 v := by
  rw [deg_eq, deg_eq]
  apply Finset.card_le_card
  intro w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun hw => h hw
lemma sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v, (deg G v : ℝ) = 2 * (edges G).card := by
  have h1 : ∀ v, deg G v = G.degree v := by
    intro v
    rw [deg_eq, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have h2 : edges G = G.edgeFinset := by unfold edges; congr
  have := SimpleGraph.sum_degrees_eq_twice_card_edges G
  simp only [h1]
  rw [h2]
  exact_mod_cast this
lemma copyEdges_adj {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G)
    {e : Sym2 (Fin n)} (he : e ∈ copyEdges c) : e ∈ G.edgeSet := by
  unfold copyEdges at he
  rw [Finset.mem_filter] at he
  have := he.1
  unfold edges at this
  simpa using this
lemma copyUnion_adj {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    (D : Finset (Appearance H G)) (v w : Fin n) :
    (copyUnion D).Adj v w ↔ (∃ c ∈ D, s(v, w) ∈ copyEdges c) ∧ v ≠ w := by
  unfold copyUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  rfl
lemma copyUnion_mono {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    {D' D : Finset (Appearance H G)} (h : D' ⊆ D) : copyUnion D' ≤ copyUnion D := by
  intro v w hvw
  rw [copyUnion_adj] at hvw ⊢
  obtain ⟨⟨c, hc, he⟩, hne⟩ := hvw
  exact ⟨⟨c, h hc, he⟩, hne⟩
lemma card_through_le {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    (D : Finset (Appearance H G)) (hdis : EdgeDisjoint D) (v : Fin n) :
    (D.filter fun c => ∃ e ∈ copyEdges c, v ∈ e).card ≤ deg (copyUnion D) v := by
  rw [deg_eq]
  set N := Finset.univ.filter fun w => (copyUnion D).Adj v w
  have hsub : (D.filter fun c => ∃ e ∈ copyEdges c, v ∈ e) ⊆
      N.biUnion (fun w => D.filter fun c => s(v, w) ∈ copyEdges c) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hcD, e, he, hve⟩ := hc
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    rw [Finset.mem_biUnion]
    refine ⟨w, ?_, ?_⟩
    · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [copyUnion_adj]
      refine ⟨⟨c, hcD, he⟩, ?_⟩
      have := copyEdges_adj c he
      exact (SimpleGraph.mem_edgeSet G).1 this |>.ne
    · rw [Finset.mem_filter]; exact ⟨hcD, he⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ N, (D.filter fun c => s(v, w) ∈ copyEdges c).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ N, 1 := by
      apply Finset.sum_le_sum
      intro w _
      apply Finset.card_le_one.2
      intro c hc d hd
      rw [Finset.mem_filter] at hc hd
      by_contra hcd
      have := hdis c hc.1 d hd.1 hcd
      exact Finset.disjoint_left.1 this hc.2 hd.2
    _ = N.card := by simp
lemma clean_aux {n : ℕ} (H : Pattern) (G : SimpleGraph (Fin n)) (C : Finset (Appearance H G))
    (hdis : EdgeDisjoint C) (β : ℝ) (hβ : 0 < β) :
    ∀ m (D : Finset (Appearance H G)), D ⊆ C → D.card = m →
      ∀ B : Finset (Fin n), (∀ v ∈ B, deg (copyUnion D) v = 0) →
      ∃ C' ⊆ D, (D.card : ℝ) - β / 4 * ∑ v ∈ Bᶜ, (deg G v : ℝ) ≤ C'.card ∧
        ∀ v, 0 < deg (copyUnion C') v → β / 4 * deg G v ≤ deg (copyUnion C') v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro D hDC hDm B hB
  have hdisD : EdgeDisjoint D := fun c hc d hd hcd => hdis c (hDC hc) d (hDC hd) hcd
  by_cases hbad : ∃ v, 0 < deg (copyUnion D) v ∧ (deg (copyUnion D) v : ℝ) < β / 4 * deg G v
  · obtain ⟨v, hvpos, hvlt⟩ := hbad
    have hvB : v ∉ B := fun hv => by rw [hB v hv] at hvpos; exact lt_irrefl _ hvpos
    set D' := D.filter fun c => ¬ ∃ e ∈ copyEdges c, v ∈ e with hD'
    set R := D.filter fun c => ∃ e ∈ copyEdges c, v ∈ e with hR
    have hcard : R.card + D'.card = D.card := Finset.card_filter_add_card_filter_not _
    have hRle : R.card ≤ deg (copyUnion D) v := card_through_le D hdisD v
    have hD'sub : D' ⊆ D := Finset.filter_subset _ _
    have hdeg0 : deg (copyUnion D') v = 0 := by
      rw [deg_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hadj
      rw [copyUnion_adj] at hadj
      obtain ⟨⟨c, hc, he⟩, _⟩ := hadj
      rw [Finset.mem_filter] at hc
      exact hc.2 ⟨_, he, Sym2.mem_mk_left _ _⟩
    have hlt : D'.card < D.card := by
      have hRpos : 0 < R.card := by
        rw [deg_eq] at hvpos
        obtain ⟨w, hw⟩ := Finset.card_pos.1 hvpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [copyUnion_adj] at hw
        obtain ⟨⟨c, hc, he⟩, _⟩ := hw
        exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, _, he, Sym2.mem_mk_left _ _⟩⟩
      omega
    have hB' : ∀ u ∈ insert v B, deg (copyUnion D') u = 0 := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hdeg0
      · exact Nat.le_zero.1 ((deg_mono (copyUnion_mono hD'sub) u).trans (hB u hu).le)
    obtain ⟨C', hC'sub, hC'card, hC'good⟩ :=
      ih D'.card (hDm ▸ hlt) D' (hD'sub.trans hDC) rfl (insert v B) hB'
    refine ⟨C', hC'sub.trans hD'sub, ?_, hC'good⟩
    have hsum : ∑ u ∈ Bᶜ, (deg G u : ℝ) = deg G v + ∑ u ∈ (insert v B)ᶜ, (deg G u : ℝ) := by
      rw [Finset.compl_insert]
      exact (Finset.add_sum_erase _ (fun u => (deg G u : ℝ)) (by simpa using hvB)).symm
    rw [hsum]
    have hcard' : (D.card : ℝ) = R.card + D'.card := by exact_mod_cast hcard.symm
    have hRle' : (R.card : ℝ) ≤ deg (copyUnion D) v := by exact_mod_cast hRle
    nlinarith
  · push Not at hbad
    refine ⟨D, subset_refl _, ?_, fun v hv => hbad v hv⟩
    have : 0 ≤ β / 4 * ∑ v ∈ Bᶜ, (deg G v : ℝ) := by positivity
    linarith
theorem _root_.WeakGraphOracles.OneSided.W8.clean {n : ℕ} (H : Pattern) (G : SimpleGraph (Fin n)) (C : Finset (Appearance H G))
    (hdis : EdgeDisjoint C) (β : ℝ) (hβ : 0 < β) :
    ∃ C' ⊆ C, (C.card : ℝ) - β / 2 * (edges G).card ≤ C'.card ∧
      ∀ v, 0 < deg (copyUnion C') v → β / 4 * deg G v ≤ deg (copyUnion C') v := by
  obtain ⟨C', hsub, hcard, hgood⟩ :=
    clean_aux H G C hdis β hβ C.card C (subset_refl _) rfl ∅ (by simp)
  refine ⟨C', hsub, ?_, hgood⟩
  rw [Finset.compl_empty] at hcard
  have := sum_deg G
  rw [this] at hcard
  linarith
end Clean
end Transfer
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace NoTree
open scoped ENNReal
lemma card_edges_eq {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    (edges G).card = G.edgeFinset.card := by
  unfold edges
  congr
  exact Subsingleton.elim _ _
lemma turan_bound {n r : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r + 1)) :
    2 * r * (edges G).card ≤ (r - 1) * n ^ 2 := by
  classical
  have h1 := hG.card_edgeFinset_le
  simp only [Fintype.card_fin] at h1
  rw [← SimpleGraph.card_edgeFinset_turanGraph] at h1
  have h2 := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := n) (r := r)
  rw [card_edges_eq G]
  calc 2 * r * G.edgeFinset.card ≤ 2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card := by
        gcongr
    _ ≤ _ := h2
lemma cliqueFree_of_free (H : Pattern) {n : ℕ} (G : SimpleGraph (Fin n))
    (hfree : IsEmpty (Appearance H G)) : G.CliqueFree H.order := by
  rw [SimpleGraph.cliqueFree_iff]
  refine ⟨fun c => hfree.false ?_⟩
  exact c.comp (SimpleGraph.Copy.ofLE _ _ le_top)
lemma mem_edges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ edges G ↔ e ∈ G.edgeSet := by
  classical
  unfold edges
  exact SimpleGraph.mem_edgeFinset
lemma edges_delete_top {n : ℕ} (D : Finset (Sym2 (Fin n)))
    (hD : D ⊆ edges (⊤ : SimpleGraph (Fin n))) :
    (edges (delete (⊤ : SimpleGraph (Fin n)) D)).card + D.card =
      (edges (⊤ : SimpleGraph (Fin n))).card := by
  classical
  have : edges (delete (⊤ : SimpleGraph (Fin n)) D) = edges (⊤ : SimpleGraph (Fin n)) \ D := by
    ext e
    rw [Finset.mem_sdiff, mem_edges, mem_edges]
    simp [delete, SimpleGraph.edgeSet_deleteEdges]
  rw [this]
  exact Finset.card_sdiff_add_card_eq_card hD
lemma card_edges_top (n : ℕ) :
    ((edges (⊤ : SimpleGraph (Fin n))).card : ℝ) = n * (n - 1) / 2 := by
  classical
  rw [card_edges_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.cast_choose_two]
theorem top_far (F : Finset Pattern) (H : Pattern) (hH : H ∈ F) (h2 : 2 ≤ H.order) (n : ℕ)
    (hn : 2 * H.order ≤ n) :
    EdgeFar F (1 / (2 * (H.order : ℝ))) (⊤ : SimpleGraph (Fin n)) := by
  classical
  set ρ := H.order with hρdef
  have hρ : (2 : ℝ) ≤ ρ := by exact_mod_cast h2
  have hnρ : (2 * ρ : ℝ) ≤ n := by exact_mod_cast hn
  set L : ℝ := ((n : ℝ) ^ 2 - ρ * n) / (2 * ρ) with hL
  have hLpos : 0 < L := by
    rw [hL]; apply div_pos _ (by positivity)
    nlinarith
  unfold EdgeFar deletionDistance
  rw [card_edges_top]
  calc ENNReal.ofReal (1 / (2 * (ρ : ℝ)) * (n * (n - 1) / 2)) < ENNReal.ofReal L := by
        rw [ENNReal.ofReal_lt_ofReal_iff hLpos, hL, one_div, ← div_eq_inv_mul,
          div_lt_div_iff₀ (by positivity) (by positivity)]
        have hx : 0 < (n : ℝ) * (n - 2 * ρ + 1) := mul_pos (by linarith) (by linarith)
        have hρ0 : (0 : ℝ) < ρ := by linarith
        nlinarith [mul_pos hx hρ0]
    _ ≤ _ := by
      refine le_iInf fun D => le_iInf fun hD => le_iInf fun hfree => ?_
      have hfH := hfree H hH
      have hcf : (delete (⊤ : SimpleGraph (Fin n)) D).CliqueFree ((ρ - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega)]
        exact cliqueFree_of_free H _ hfH
      have hT := turan_bound (n := n) (r := ρ - 1) _ hcf
      have hsum := edges_delete_top D hD
      set M := (edges (delete (⊤ : SimpleGraph (Fin n)) D)).card
      have hsumR : (M : ℝ) + D.card = n * (n - 1) / 2 := by
        rw [← card_edges_top]; exact_mod_cast hsum
      have hTR : (2 * ((ρ : ℝ) - 1)) * M ≤ ((ρ : ℝ) - 1 - 1) * n ^ 2 := by
        have : ((2 * (ρ - 1) * M : ℕ) : ℝ) ≤ (((ρ - 1 - 1) * n ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hT
        push_cast [Nat.cast_sub (show 1 ≤ ρ by omega),
          Nat.cast_sub (show 1 ≤ ρ - 1 by omega)] at this
        linarith
      have hDle : L ≤ D.card := by
        rw [hL, div_le_iff₀ (by positivity)]
        have hD0 : (0 : ℝ) ≤ D.card := by positivity
        nlinarith
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hDle
def vertsOne {n : ℕ} : Query n × Reply n → Finset (Fin n)
  | (_, Reply.edge u w) => {u, w}
  | (Query.randomNeighbor v, Reply.neighbor w) => {v, w}
  | _ => ∅
def verts {n : ℕ} : List (Query n × Reply n) → Finset (Fin n)
  | [] => ∅
  | x :: t => vertsOne x ∪ verts t
lemma card_vertsOne {n : ℕ} (x : Query n × Reply n) : (vertsOne x).card ≤ 2 := by
  rcases x with ⟨a, r⟩
  cases r with
  | edge u w => exact Finset.card_le_two
  | neighbor w =>
    cases a with
    | randomEdge => simp [vertsOne]
    | randomNeighbor v => exact Finset.card_le_two
  | noEdge => simp [vertsOne]
  | isolated => simp [vertsOne]
lemma card_verts {n : ℕ} (t : List (Query n × Reply n)) : (verts t).card ≤ 2 * t.length := by
  induction t with
  | nil => simp [verts]
  | cons x t ih =>
    simp only [verts, List.length_cons]
    calc (vertsOne x ∪ verts t).card ≤ (vertsOne x).card + (verts t).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + 2 * t.length := by have := card_vertsOne x; omega
      _ = 2 * (t.length + 1) := by ring
lemma vertsOne_subset {n : ℕ} {x : Query n × Reply n} {t : List (Query n × Reply n)}
    (h : x ∈ t) : vertsOne x ⊆ verts t := by
  induction t with
  | nil => simp at h
  | cons y t ih =>
    simp only [verts]
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right
lemma mem_verts_of_adj {n : ℕ} {t : List (Query n × Reply n)} {x y : Fin n}
    (h : (observedGraph t).Adj x y) : x ∈ verts t := by
  unfold observedGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨a, r, hmem, h1 | h2⟩, -⟩ := h
  · obtain ⟨u, v, rfl, he⟩ := h1
    apply vertsOne_subset hmem
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [vertsOne]
  · obtain ⟨v, w, rfl, rfl, he⟩ := h2
    apply vertsOne_subset hmem
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [vertsOne]
def newEdge {n : ℕ} : Query n × Reply n → Option (Fin n × Fin n)
  | (_, Reply.edge u w) => some (u, w)
  | (Query.randomNeighbor v, Reply.neighbor w) => some (v, w)
  | _ => none
noncomputable def edgeOf {n : ℕ} (x : Query n × Reply n) : SimpleGraph (Fin n) :=
  match newEdge x with
  | some (u, w) => SimpleGraph.edge u w
  | none => ⊥
lemma obs_snoc {n : ℕ} (pre : List (Query n × Reply n)) (x : Query n × Reply n) :
    observedGraph (pre ++ [x]) ≤ observedGraph pre ⊔ edgeOf x := by
  intro p q h
  unfold observedGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨a, r, hmem, hh⟩, hne⟩ := h
  rcases List.mem_append.1 hmem with hm | hm
  · left
    unfold observedGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨a, r, hm, hh⟩, hne⟩
  · right
    simp only [List.mem_singleton] at hm
    subst hm
    rcases hh with ⟨u, v, rfl, he⟩ | ⟨v, w, rfl, rfl, he⟩
    · simp only [edgeOf, newEdge]
      rw [SimpleGraph.edge_adj]
      refine ⟨?_, hne⟩
      rcases Sym2.eq_iff.1 he with h | h <;> tauto
    · simp only [edgeOf, newEdge]
      rw [SimpleGraph.edge_adj]
      refine ⟨?_, hne⟩
      rcases Sym2.eq_iff.1 he with h | h <;> tauto
def Bad {n : ℕ} (V : Finset (Fin n)) (x : Query n × Reply n) : Prop :=
  ∃ u w, newEdge x = some (u, w) ∧ w ∈ V
lemma acyc_snoc {n : ℕ} (pre : List (Query n × Reply n)) (x : Query n × Reply n)
    (hpre : (observedGraph pre).IsAcyclic) (hx : ¬ Bad (verts pre) x) :
    (observedGraph (pre ++ [x])).IsAcyclic := by
  apply SimpleGraph.IsAcyclic.anti (obs_snoc pre x)
  unfold edgeOf
  rcases hne : newEdge x with _ | ⟨u, w⟩
  · simpa using hpre
  · simp only
    have hw : w ∉ verts pre := fun hw => hx ⟨u, w, hne, hw⟩
    by_cases huw : u = w
    · subst huw; simpa [SimpleGraph.edge_self_eq_bot] using hpre
    · apply SimpleGraph.IsAcyclic.sup_edge_of_not_reachable _ hpre
      intro hr
      obtain ⟨p⟩ := hr.symm
      cases p with
      | nil => exact huw rfl
      | cons h _ => exact hw (mem_verts_of_adj h)
lemma observedGraph_nil_acyclic {n : ℕ} :
    (observedGraph ([] : List (Query n × Reply n))).IsAcyclic := by
  apply SimpleGraph.IsAcyclic.anti _ SimpleGraph.isAcyclic_bot
  intro x y h
  unfold observedGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨a, r, hmem, -⟩, -⟩ := h
  simp at hmem
lemma deg_top {n : ℕ} (v : Fin n) : deg (⊤ : SimpleGraph (Fin n)) v = n - 1 := by
  classical
  unfold deg
  calc _ = (Finset.univ.erase v).card := by
        congr 1; ext w; simp [SimpleGraph.top_adj, eq_comm]
    _ = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
lemma card_oriented_top {n : ℕ} : (orientedEdges (⊤ : SimpleGraph (Fin n))).card = n * (n - 1) := by
  classical
  rw [card_orientedEdges, card_edges_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
lemma prob_bad_le {n : ℕ} (hn : 2 ≤ n) (V : Finset (Fin n)) (a : Query n) :
    prob (oracle (⊤ : SimpleGraph (Fin n)) a) (fun r => Bad V (a, r)) ≤
      (V.card : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hn1 : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  cases a with
  | randomNeighbor v =>
    calc prob (oracle ⊤ (Query.randomNeighbor v)) (fun r => Bad V (Query.randomNeighbor v, r))
        ≤ prob (oracle ⊤ (Query.randomNeighbor v)) (fun r => r ∈ ⋃ w ∈ V, {Reply.neighbor w}) := by
          apply prob_mono_support
          intro r hr hb
          obtain ⟨u, w, hne, hw⟩ := hb
          have hs := oracle_support _ _ r hr
          cases r with
          | edge u' w' => exact absurd (hs.1 u' w' rfl).1 (by simp)
          | neighbor w' =>
            simp only [newEdge, Option.some.injEq, Prod.mk.injEq] at hne
            obtain ⟨-, rfl⟩ := hne
            simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
            exact ⟨w', hw, rfl⟩
          | noEdge => simp [newEdge] at hne
          | isolated => simp [newEdge] at hne
      _ ≤ ∑ w ∈ V, prob (oracle ⊤ (Query.randomNeighbor v)) (fun r => r ∈ ({Reply.neighbor w} : Set (Reply n))) :=
          MeasureTheory.measure_biUnion_finset_le V _
      _ ≤ ∑ _w ∈ V, ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          apply Finset.sum_le_sum
          intro w _
          unfold prob
          simp only [Set.ofPred_mem_eq]
          rw [PMF.toOuterMeasure_apply_singleton, oracle_neighbor_apply, deg_top]
          split_ifs <;> simp
      _ = (V.card : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  | randomEdge =>
    have hpos : ((n * (n - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by
      have : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      exact_mod_cast this
    calc prob (oracle ⊤ Query.randomEdge) (fun r => Bad V (Query.randomEdge, r))
        ≤ prob (oracle ⊤ Query.randomEdge)
            (fun r => r ∈ ⋃ w ∈ V, ⋃ u ∈ (Finset.univ : Finset (Fin n)), {Reply.edge u w}) := by
          apply prob_mono
          intro r hb
          obtain ⟨u, w, hne, hw⟩ := hb
          cases r with
          | edge u' w' =>
            simp only [newEdge, Option.some.injEq, Prod.mk.injEq] at hne
            obtain ⟨rfl, rfl⟩ := hne
            simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Finset.mem_univ,
              true_and]
            exact ⟨w', hw, u', rfl⟩
          | neighbor w' => simp [newEdge] at hne
          | noEdge => simp [newEdge] at hne
          | isolated => simp [newEdge] at hne
      _ ≤ ∑ w ∈ V, prob (oracle ⊤ Query.randomEdge)
            (fun r => r ∈ ⋃ u ∈ (Finset.univ : Finset (Fin n)), ({Reply.edge u w} : Set (Reply n))) :=
          MeasureTheory.measure_biUnion_finset_le V _
      _ ≤ ∑ _w ∈ V, ∑ _u ∈ (Finset.univ : Finset (Fin n)), ((n * (n - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
          apply Finset.sum_le_sum
          intro w _
          calc _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin n)), prob (oracle ⊤ Query.randomEdge)
                (fun r => r ∈ ({Reply.edge u w} : Set (Reply n))) :=
                MeasureTheory.measure_biUnion_finset_le _ _
            _ ≤ _ := by
                apply Finset.sum_le_sum
                intro u _
                unfold prob
                simp only [Set.ofPred_mem_eq]
                rw [PMF.toOuterMeasure_apply_singleton, oracle_edge_apply, card_oriented_top]
                split_ifs <;> simp
      _ = (V.card : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul, div_eq_mul_inv, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl (by exact_mod_cast (show n ≠ 0 by omega)))
              (Or.inl (ENNReal.natCast_ne_top n))]
          rw [← mul_assoc (n : ℝ≥0∞),
            ENNReal.mul_inv_cancel (by exact_mod_cast (show n ≠ 0 by omega))
              (ENNReal.natCast_ne_top n), one_mul]
theorem birthday {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (τ : QueryTree (Query n) (Reply n) d) :
    ∀ pre : List (Query n × Reply n), (observedGraph pre).IsAcyclic →
    prob (executeTree (oracle (⊤ : SimpleGraph (Fin n))) τ)
        (fun o => ¬ (observedGraph (pre ++ o.2)).IsAcyclic)
      ≤ ((d * (2 * pre.length + 2 * d) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
  classical
  induction τ with
  | stop b =>
    intro pre hpre
    simp only [executeTree]
    rw [prob_pure]
    simp [hpre]
  | @ask q a next ih =>
    intro pre hpre
    simp only [executeTree]
    rw [prob_bind]
    simp only [prob_map]
    set K := oracle (⊤ : SimpleGraph (Fin n))
    set c : ℝ≥0∞ := ((q * (2 * (pre.length + 1) + 2 * q) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞)
    have hf : ∀ r, prob (executeTree K (next r))
        (fun x => ¬ (observedGraph (pre ++ (a, r) :: x.2)).IsAcyclic) ≤
          (if Bad (verts pre) (a, r) then 1 else 0) + c := by
      intro r
      by_cases hb : Bad (verts pre) (a, r)
      · simp only [hb, if_true]
        exact le_add_right (prob_le_one _ _)
      · simp only [hb, if_false, zero_add]
        have := ih r (pre ++ [(a, r)]) (acyc_snoc pre (a, r) hpre hb)
        simp only [List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton] at this
        exact this
    calc ∑' r, K a r * prob (executeTree K (next r))
          (fun x => ¬ (observedGraph (pre ++ (a, r) :: x.2)).IsAcyclic)
        ≤ ∑' r, K a r * ((if Bad (verts pre) (a, r) then 1 else 0) + c) := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          gcongr
          exact hf r
      _ = ∑' r, K a r * (if Bad (verts pre) (a, r) then 1 else 0) + ∑' r, K a r * c := by
          rw [← ENNReal.tsum_add]
          congr 1; ext r; ring
      _ = prob (K a) (fun r => Bad (verts pre) (a, r)) + c := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          congr 1
      _ ≤ ((verts pre).card : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) + c := by
          gcongr; exact prob_bad_le hn _ a
      _ ≤ ((2 * pre.length : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) + c := by
          gcongr; exact_mod_cast card_verts pre
      _ ≤ (((q + 1) * (2 * pre.length + 2 * (q + 1)) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.div_add_div_same]
          gcongr
          rw [← Nat.cast_add]
          exact_mod_cast (by nlinarith)
lemma disc_not_acyclic {n : ℕ} (F : Finset Pattern) (hcyc : ∀ H ∈ F, ¬ H.graph.IsAcyclic)
    (G : SimpleGraph (Fin n)) (hd : Disc F G) : ¬ G.IsAcyclic := by
  rintro hac
  obtain ⟨H, hH, ⟨c⟩⟩ := hd
  exact hcyc H hH (hac.comap c.toHom c.injective)
lemma two_le_order (H : Pattern) (hH : EligiblePattern H) : 2 ≤ H.order := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he⟩ := Finset.card_pos.1 hH.2
  have he' : e ∈ H.graph.edgeSet := by
    have : edges H.graph = H.graph.edgeFinset := by unfold edges; congr
    rw [this, SimpleGraph.mem_edgeFinset] at he
    exact he
  induction e using Sym2.ind with
  | _ a b =>
    have hab := H.graph.ne_of_adj he'
    apply hab
    ext
    have := a.isLt; have := b.isLt
    omega
theorem _root_.WeakGraphOracles.OneSided.W8.no_tree (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (hne : F.Nonempty)
    (hnt : ∀ T ∈ F, ¬ T.graph.IsTree) : ¬ GEN1Testable F := by
  classical
  intro hT
  obtain ⟨H, hH⟩ := hne
  have hHel := (hF H hH).1
  have hcyc : ∀ H' ∈ F, ¬ H'.graph.IsAcyclic := fun H' hH' hac =>
    hnt H' hH' ⟨(hF H' hH').1.1, hac⟩
  have hρ := two_le_order H hHel
  obtain ⟨q, hq⟩ := hT (1 / (2 * (H.order : ℝ))) (by positivity)
  set n := 3 * q ^ 2 + 2 * H.order + 2 with hn
  obtain ⟨A, hA⟩ := hq n
  have hfar := top_far F H hH hρ n (by omega)
  have h1 := (hA.2 ⊤ trivial).2 hfar
  have h2 := reject_le_disc F A (fun G' hG' => (hA.2 G' trivial).1 hG') ⊤
  have hn2 : 2 ≤ n := by omega
  have h3 : prob (run A ⊤) (fun out => Disc F (observedGraph out.2)) ≤
      ((q * (2 * 0 + 2 * q) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
    unfold run executePolicy
    apply prob_bind_le
    intro τ _
    calc prob (executeTree (oracle ⊤) τ) (fun out => Disc F (observedGraph out.2))
        ≤ prob (executeTree (oracle ⊤) τ)
            (fun o => ¬ (observedGraph ([] ++ o.2)).IsAcyclic) := by
          apply prob_mono
          intro o ho
          simpa using disc_not_acyclic F hcyc _ ho
      _ ≤ _ := by
          have := birthday hn2 τ [] observedGraph_nil_acyclic
          simpa using this
  have hne_top : ((q * (2 * 0 + 2 * q) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := by
    apply ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  have h4 := ENNReal.toReal_mono hne_top h3
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h4
  have hn1 : ((n - 1 : ℕ) : ℝ) = 3 * q ^ 2 + 2 * H.order + 1 := by
    rw [hn]; push_cast [show 3 * q ^ 2 + 2 * H.order + 2 - 1 = 3 * q ^ 2 + 2 * H.order + 1 by omega]
    ring
  rw [hn1] at h4
  have h5 : (2 : ℝ) / 3 ≤ ((q * (2 * 0 + 2 * q) : ℕ) : ℝ) / (3 * q ^ 2 + 2 * H.order + 1) :=
    h1.trans (h2.trans h4)
  rw [le_div_iff₀ (by positivity)] at h5
  push_cast at h5
  have : (0 : ℝ) ≤ H.order := by positivity
  nlinarith
end NoTree
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Tree
open scoped ENNReal
section Det
variable {n r : ℕ} (T : SimpleGraph (Fin r)) (ρ : Fin n → Fin r) (H : SimpleGraph (Fin n))
def Ful : ℕ → Fin n → Prop
  | 0, _ => True
  | j + 1, v => ∀ b, T.Adj (ρ v) b → ∃ w, H.Adj v w ∧ ρ w = b ∧ Ful j w
lemma Ful_mono {H H' : SimpleGraph (Fin n)} (hHH : H ≤ H') :
    ∀ (j : ℕ) (v : Fin n), Ful T ρ H j v → Ful T ρ H' j v
  | 0, _, _ => trivial
  | j + 1, v, h => by
      intro b hb
      obtain ⟨w, hw, hρ, hf⟩ := h b hb
      exact ⟨w, hHH hw, hρ, Ful_mono hHH j w hf⟩
noncomputable def wit (j : ℕ) (v : Fin n) (b : Fin r) : Fin n := by
  classical
  exact if h : ∃ w, H.Adj v w ∧ ρ w = b ∧ Ful T ρ H j w then h.choose else v
lemma wit_spec (i : ℕ) (x : Fin n) (b : Fin r) (hx : Ful T ρ H (i + 1) x) (hb : T.Adj (ρ x) b) :
    H.Adj x (wit T ρ H i x b) ∧ ρ (wit T ρ H i x b) = b ∧ Ful T ρ H i (wit T ρ H i x b) := by
  classical
  have h : ∃ w, H.Adj x w ∧ ρ w = b ∧ Ful T ρ H i w := hx b hb
  unfold wit
  rw [dif_pos h]
  exact h.choose_spec
noncomputable def follow : (j : ℕ) → (v : Fin n) → {t a : Fin r} → T.Walk t a → Fin n
  | _, v, _, _, SimpleGraph.Walk.nil => v
  | j, v, _, _, SimpleGraph.Walk.cons (v := b) _ p => follow (j - 1) (wit T ρ H (j - 1) v b) p
lemma follow_spec : ∀ {t a : Fin r} (p : T.Walk t a) (j : ℕ) (v : Fin n), ρ v = t →
    p.length ≤ j → Ful T ρ H j v →
    ρ (follow T ρ H j v p) = a ∧ Ful T ρ H (j - p.length) (follow T ρ H j v p)
  | _, _, SimpleGraph.Walk.nil, j, v, hv, _, hf => by
      simp only [follow, SimpleGraph.Walk.length_nil, Nat.sub_zero]; exact ⟨hv, hf⟩
  | _, _, SimpleGraph.Walk.cons (v := b) hab p, j, v, hv, hl, hf => by
      simp only [SimpleGraph.Walk.length_cons] at hl
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hw := wit_spec T ρ H j' v b hf (hv ▸ hab)
      have := follow_spec p j' (wit T ρ H j' v b) hw.2.1 (by omega) hw.2.2
      simp only [follow, Nat.add_sub_cancel, SimpleGraph.Walk.length_cons]
      refine ⟨this.1, ?_⟩
      have e : j' + 1 - (p.length + 1) = j' - p.length := by omega
      rw [e]; exact this.2
lemma follow_concat : ∀ {t a : Fin r} (p : T.Walk t a) {b : Fin r} (h : T.Adj a b) (j : ℕ)
    (v : Fin n), follow T ρ H j v (p.concat h) =
      wit T ρ H (j - p.length - 1) (follow T ρ H j v p) b
  | _, _, SimpleGraph.Walk.nil, b, h, j, v => by
      simp [SimpleGraph.Walk.concat_nil, follow]
  | _, _, SimpleGraph.Walk.cons (v := c) hc p, b, h, j, v => by
      rw [SimpleGraph.Walk.concat_cons]
      simp only [follow, SimpleGraph.Walk.length_cons]
      rw [follow_concat p h]
      congr 1
      omega
lemma tree_path_edge (hT : T.IsTree) (t0 : Fin r) (P : ∀ a, T.Walk t0 a)
    (hP : ∀ a, (P a).IsPath) (a b : Fin r) (hab : T.Adj a b) :
    P b = (P a).concat hab ∨ P a = (P b).concat hab.symm := by
  classical
  have uniq : ∀ c (q : T.Walk t0 c), q.IsPath → q = P c := fun c q hq =>
    (hT.existsUnique_path t0 c).unique hq (hP c)
  by_cases hb : b ∈ (P a).support
  · by_cases ha : a ∈ (P b).support
    · exfalso
      have h1 : ((P a).takeUntil b hb) = P b := uniq b _ ((hP a).takeUntil hb)
      have h2 : ((P b).takeUntil a ha) = P a := uniq a _ ((hP b).takeUntil ha)
      have l1 := SimpleGraph.Walk.length_takeUntil_lt_length (p := P a) hb hab.ne.symm
      have l2 := SimpleGraph.Walk.length_takeUntil_lt_length (p := P b) ha hab.ne
      rw [h1] at l1; rw [h2] at l2; omega
    · right; exact (uniq a _ ((hP b).concat ha hab.symm)).symm
  · left; exact (uniq b _ ((hP a).concat hb hab)).symm
theorem appearance_of_Ful (hT : T.IsTree) (j : ℕ) (hj : r ≤ j + 1) (u : Fin n)
    (hu : Ful T ρ H j u) : Nonempty (SimpleGraph.Copy T H) := by
  classical
  set t0 := ρ u
  have hex : ∀ a, ∃ q : T.Walk t0 a, q.IsPath := fun a => (hT.existsUnique_path t0 a).exists
  choose P hP using hex
  have hlen : ∀ a, (P a).length ≤ j := fun a => by
    have := (hP a).length_lt; simp at this; omega
  have hspec : ∀ a, ρ (follow T ρ H j u (P a)) = a ∧
      Ful T ρ H (j - (P a).length) (follow T ρ H j u (P a)) := fun a =>
    follow_spec T ρ H (P a) j u rfl (hlen a) hu
  let φ : Fin r → Fin n := fun a => follow T ρ H j u (P a)
  have hadj1 : ∀ a b (hab : T.Adj a b), P b = (P a).concat hab → H.Adj (φ a) (φ b) := by
    intro a b hab he
    have hlb : (P a).length + 1 ≤ j := by
      have := hlen b; rw [he, SimpleGraph.Walk.length_concat] at this; exact this
    have hφb : φ b = wit T ρ H (j - (P a).length - 1) (φ a) b := by
      show follow T ρ H j u (P b) = _
      rw [he, follow_concat]
    have hf := (hspec a).2
    have e : j - (P a).length = (j - (P a).length - 1) + 1 := by omega
    rw [e] at hf
    have := wit_spec T ρ H (j - (P a).length - 1) (φ a) b hf (by rw [(hspec a).1]; exact hab)
    rw [hφb]; exact this.1
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · intro a b hab
    rcases tree_path_edge T hT t0 P hP a b hab with h | h
    · exact hadj1 a b hab h
    · exact (hadj1 b a hab.symm h).symm
  · intro a b he
    exact (hspec a).1.symm.trans ((congrArg ρ he).trans (hspec b).1)
end Det
section Count
variable {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance T G))
lemma copyUnion_adj (x y : Fin n) :
    (copyUnion C).Adj x y ↔ x ≠ y ∧ ∃ c ∈ C, s(x, y) ∈ copyEdges c := by
  unfold copyUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_setOf_eq]
  tauto
lemma copyUnion_adj_of (c : Appearance T G) (hc : c ∈ C) (a b : Fin T.order)
    (hab : T.graph.Adj a b) : (copyUnion C).Adj (c a) (c b) := by
  rw [copyUnion_adj]
  refine ⟨fun h => hab.ne (c.injective h), c, hc, ?_⟩
  rw [mem_copyEdges]
  exact ⟨a, b, hab, rfl⟩
variable {C}
lemma copyUnion_adj_roles (ρ : Fin n → Fin T.order) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a)
    {v w : Fin n} (h : (copyUnion C).Adj v w) :
    ∃ c ∈ C, v = c (ρ v) ∧ w = c (ρ w) ∧ T.graph.Adj (ρ v) (ρ w) := by
  rw [copyUnion_adj] at h
  obtain ⟨_, c, hc, he⟩ := h
  rw [mem_copyEdges] at he
  obtain ⟨a, b, hab, he⟩ := he
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2
    rw [hρ c hc, hρ c hc]
    exact ⟨c, hc, rfl, rfl, hab⟩
  · subst h1 h2
    rw [hρ c hc, hρ c hc]
    exact ⟨c, hc, rfl, rfl, hab.symm⟩
lemma copy_eq_of_edge (hdis : EdgeDisjoint C) {c c' : Appearance T G} (hc : c ∈ C) (hc' : c' ∈ C)
    {a b a' b' : Fin T.order} (hab : T.graph.Adj a b) (hab' : T.graph.Adj a' b')
    (he : s(c a, c b) = s(c' a', c' b')) : c = c' := by
  by_contra hne
  have hd := hdis c hc c' hc' hne
  have h1 : s(c a, c b) ∈ copyEdges c := (mem_copyEdges c _).2 ⟨a, b, hab, rfl⟩
  have h2 : s(c a, c b) ∈ copyEdges c' := (mem_copyEdges c' _).2 ⟨a', b', hab', he⟩
  exact Finset.disjoint_left.1 hd h1 h2
open Classical in
lemma deg_le_role (hdis : EdgeDisjoint C) (ρ : Fin n → Fin T.order)
    (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ) (hk : (edges T.graph).card ≤ k) (v : Fin n)
    (b : Fin T.order) (hb : T.graph.Adj (ρ v) b) :
    deg (copyUnion C) v ≤
      k * (Finset.univ.filter fun w => (copyUnion C).Adj v w ∧ ρ w = b).card := by
  classical
  set Wb := (Finset.univ.filter fun w => (copyUnion C).Adj v w ∧ ρ w = b)
  set NT := (Finset.univ.filter fun b' => T.graph.Adj (ρ v) b')
  have hNT : NT.card ≤ k := by
    refine le_trans ?_ hk
    unfold edges
    refine Finset.card_le_card_of_injOn (fun b' => s(ρ v, b')) ?_ ?_
    · intro b' hb'
      simp only [NT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb'
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hb'
    · intro x _ y _ hxy
      simp only at hxy
      rcases Sym2.eq_iff.1 hxy with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · rw [← h1, h2]
  have hcw : ∀ w, (copyUnion C).Adj v w →
      ∃ c ∈ C, v = c (ρ v) ∧ w = c (ρ w) ∧ T.graph.Adj (ρ v) (ρ w) :=
    fun w h => copyUnion_adj_roles ρ hρ h
  let f : Fin n → Fin n × Fin T.order := fun w =>
    if h : (copyUnion C).Adj v w then ((hcw w h).choose b, ρ w) else (v, ρ v)
  have hf : ∀ w (h : (copyUnion C).Adj v w), f w = ((hcw w h).choose b, ρ w) :=
    fun w h => dif_pos h
  have key : deg (copyUnion C) v ≤ (Wb ×ˢ NT).card := by
    unfold deg
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
      obtain ⟨hC, hv, _, hwa⟩ := (hcw w hw).choose_spec
      rw [hf w hw]
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Wb, NT, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨⟨?_, hρ _ hC b⟩, hwa⟩
      have := copyUnion_adj_of C _ hC (ρ v) b hb
      rwa [← hv] at this
    · intro w hw w' hw' he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
      rw [hf w hw, hf w' hw'] at he
      obtain ⟨hC, hv, hww, _⟩ := (hcw w hw).choose_spec
      obtain ⟨hC', hv', hww', _⟩ := (hcw w' hw').choose_spec
      simp only [Prod.mk.injEq] at he
      have hc : (hcw w hw).choose = (hcw w' hw').choose := by
        refine copy_eq_of_edge hdis hC hC' hb hb ?_
        rw [← hv, ← hv', he.1]
      rw [hww, hww', hc, he.2]
  rw [Finset.card_product] at key
  calc deg (copyUnion C) v ≤ Wb.card * NT.card := key
    _ ≤ Wb.card * k := Nat.mul_le_mul_left _ hNT
    _ = k * Wb.card := Nat.mul_comm _ _
end Count
lemma two_thirds_of (P : ℝ≥0∞) (h : 1 - P ≤ 1/3) (hP : P ≤ 1) : 2/3 ≤ P := by
  have h1 : (1:ℝ≥0∞) ≤ 1/3 + P := tsub_le_iff_right.mp h
  have hP' : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) hP']
  have := (ENNReal.toReal_le_toReal (by norm_num) (by simp [hP'])).2 h1
  rw [ENNReal.toReal_add (by norm_num) hP'] at this
  norm_num at this ⊢
  linarith
lemma one_sub_eq_ofReal (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ≥0∞) - (k:ℝ≥0∞)⁻¹ * 2⁻¹ = ENNReal.ofReal (1 - 1/(2*k)) := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num)]
  simp [ENNReal.mul_inv, mul_comm]
lemma real_bound (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (1 - 1/(2*k)) ^ (2 * k * (k + 2)) ≤ 1/3 := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := 1 - 1/(2*k) with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; have : 1/(2*(k:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hx1 : x ≤ 1 := by rw [hx]; have : 0 ≤ 1/(2*(k:ℝ)) := by positivity
                         linarith
  have hy : (2:ℝ) ≤ (1 + 1/(2*k)) ^ (2 * k) := by
    have := one_add_mul_le_pow (a := 1/(2*(k:ℝ))) (by
      have : 0 ≤ 1/(2*(k:ℝ)) := by positivity
      linarith) (2 * k)
    have e : ((2 * k : ℕ) : ℝ) * (1 / (2 * k)) = 1 := by push_cast; field_simp
    linarith
  have hxy : x * (1 + 1/(2*k)) ≤ 1 := by
    rw [hx]; ring_nf; have : 0 ≤ ((k:ℝ)⁻¹)^2 := by positivity
    nlinarith
  have h2k : x ^ (2 * k) ≤ 1/2 := by
    have hp : x ^ (2 * k) * (1 + 1/(2*k)) ^ (2 * k) ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) hxy
    have hpos : (0:ℝ) < (1 + 1/(2*k)) ^ (2 * k) := by positivity
    have : x ^ (2 * k) * 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hy (by positivity)) hp
    linarith
  have hpow : x ^ (2 * k * (k + 2)) ≤ (1/2) ^ (k + 2) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2k _
  have hk2 : (k:ℝ) ≤ 2 ^ k := by
    have := (Nat.lt_two_pow_self (n := k)).le
    exact_mod_cast this
  calc (k:ℝ) * x ^ (2 * k * (k + 2)) ≤ k * (1/2) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (k / 2 ^ k) / 4 := by rw [pow_add, div_pow, div_pow, one_pow, one_pow]; ring
    _ ≤ 1 / 4 := by
        have : (k:ℝ) / 2 ^ k ≤ 1 := by rw [div_le_one (by positivity)]; exact hk2
        linarith
    _ ≤ 1/3 := by norm_num
lemma ennreal_bound (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ≥0∞) * (1 - (k:ℝ≥0∞)⁻¹ * 2⁻¹) ^ (2 * k * (k + 2)) ≤ 1/3 := by
  rw [one_sub_eq_ofReal k hk, ← ENNReal.ofReal_pow (by
    have : 1/(2*(k:ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    linarith), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal ((k:ℝ) * (1 - 1/(2*k)) ^ (2 * k * (k + 2))) ≤ ENNReal.ofReal (1/3) :=
        ENNReal.ofReal_le_ofReal (real_bound k hk)
    _ = 1/3 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
lemma prob_exists_finset_le {X ι : Type} (μ : PMF X) (s : Finset ι) (P : ι → X → Prop) :
    prob μ (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob μ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty, nonpos_iff_eq_zero]
      unfold prob; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      calc prob μ (fun x => ∃ i ∈ insert a s, P i x)
          ≤ prob μ (fun x => P a x ∨ ∃ i ∈ s, P i x) := by
            apply prob_mono; intro x ⟨i, hi, hp⟩
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact Or.inl hp
            · exact Or.inr ⟨i, hi, hp⟩
        _ ≤ prob μ (P a) + prob μ (fun x => ∃ i ∈ s, P i x) := prob_or_le _ _ _
        _ ≤ _ := add_le_add le_rfl ih
lemma prob_true {X : Type} (μ : PMF X) : prob μ (fun _ => True) = 1 := by
  unfold prob
  exact (μ.toOuterMeasure_apply_eq_one_iff _).2 (fun x _ => trivial)
section Prog
variable {n : ℕ}
def round (ex : Fin n → Prog (Query n) (Reply n) Unit) (v : Fin n) :
    Prog (Query n) (Reply n) Unit :=
  Prog.ask (Query.randomNeighbor v) fun r =>
    match r with
    | Reply.neighbor w => ex w
    | _ => Prog.ret ()
def explore (s : ℕ) : ℕ → Fin n → Prog (Query n) (Reply n) Unit
  | 0, _ => Prog.ret ()
  | j + 1, v => Prog.rep (round (explore s j) v) s
def B (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => s * (B s j + 1)
lemma explore_bounded (s : ℕ) : ∀ (j : ℕ) (v : Fin n), (explore s j v).Bounded (B s j)
  | 0, _ => Prog.Bounded.ret _ _
  | j + 1, v => by
      show (Prog.rep (round (explore s j) v) s).Bounded (s * (B s j + 1))
      refine Prog.Bounded.rep ?_ s
      refine Prog.Bounded.ask _ _ _ fun r => ?_
      cases r with
      | neighbor w => exact explore_bounded s j w
      | _ => exact Prog.Bounded.ret _ _
def prog (s depth : ℕ) (n : ℕ) : Prog (Query n) (Reply n) Unit :=
  Prog.ask Query.randomEdge fun r =>
    match r with
    | Reply.edge u _ => explore s depth u
    | _ => Prog.ret ()
lemma prog_bounded (s depth n : ℕ) : (prog s depth n).Bounded (B s depth + 1) := by
  refine Prog.Bounded.ask _ _ _ fun r => ?_
  cases r with
  | edge u w => exact explore_bounded s depth u
  | _ => exact Prog.Bounded.ret _ _
end Prog
lemma observedEdges_sub_cons {n : ℕ} (x : Query n × Reply n) (t : List (Query n × Reply n)) :
    observedEdges t ⊆ observedEdges (x :: t) := by
  intro e ⟨a, r, hmem, h⟩
  exact ⟨a, r, List.mem_cons_of_mem _ hmem, h⟩
lemma observed_nbr_adj {n : ℕ} (v w : Fin n) (hvw : v ≠ w) (t : List (Query n × Reply n)) :
    (observedGraph ((Query.randomNeighbor v, Reply.neighbor w) :: t)).Adj v w := by
  unfold observedGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨Query.randomNeighbor v, Reply.neighbor w, List.mem_cons_self, Or.inr ⟨v, w, rfl, rfl, rfl⟩⟩, hvw⟩
section Analysis
variable {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance T G))
  (ρ : Fin n → Fin T.order)
def Eb (j : ℕ) (v : Fin n) (b : Fin T.order) (t : List (Query n × Reply n)) : Prop :=
  ∃ w, (observedGraph t).Adj v w ∧ ρ w = b ∧ Ful T.graph ρ (observedGraph t) j w
lemma Eb_mono (j : ℕ) (v : Fin n) (b : Fin T.order) : Prog.MonoEvent (Eb ρ j v b) := by
  intro t₁ t₂ h
  have hle1 : observedGraph t₁ ≤ observedGraph (t₁ ++ t₂) :=
    observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_left)
  have hle2 : observedGraph t₂ ≤ observedGraph (t₁ ++ t₂) :=
    observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_right)
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨w, h1, h2, h3⟩
  · exact ⟨w, hle1 h1, h2, Ful_mono _ _ hle1 j w h3⟩
  · exact ⟨w, hle2 h1, h2, Ful_mono _ _ hle2 j w h3⟩
variable {C ρ}
lemma deg_pos_of_adj {H : SimpleGraph (Fin n)} {v w : Fin n} (h : H.Adj v w) : 0 < deg H v := by
  classical
  unfold deg
  exact Finset.card_pos.2 ⟨w, by simp [h]⟩
lemma round_bound (hdis : EdgeDisjoint C) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : (edges T.graph).card ≤ k) (s j : ℕ)
    (IH : ∀ w, 0 < deg (copyUnion C) w →
      2/3 ≤ prob (Prog.run (oracle (copyUnion C)) (explore s j w))
        (fun o => Ful T.graph ρ (observedGraph o.2) j w))
    (v : Fin n) (hv : 0 < deg (copyUnion C) v) (b : Fin T.order) (hb : T.graph.Adj (ρ v) b) :
    (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ prob (Prog.run (oracle (copyUnion C)) (round (explore s j) v))
      (fun o => Eb ρ j v b o.2) := by
  classical
  set G' := copyUnion C
  set Wb := (Finset.univ.filter fun w => G'.Adj v w ∧ ρ w = b)
  have hcount : deg G' v ≤ k * Wb.card := deg_le_role hdis ρ hρ k hk v b hb
  have hWb : 0 < Wb.card := by
    by_contra h0; push Not at h0; simp at h0; rw [h0] at hcount; simp at hcount; omega
  unfold round
  rw [Prog.run_ask, prob_bind]
  have hterm : ∀ w ∈ Wb, (deg G' v : ℝ≥0∞)⁻¹ * (2/3) ≤
      oracle G' (Query.randomNeighbor v) (Reply.neighbor w) *
        prob ((Prog.run (oracle G') (explore s j w)).map
          fun o => (o.1, (Query.randomNeighbor v, Reply.neighbor w) :: o.2))
          (fun o => Eb ρ j v b o.2) := by
    intro w hw
    simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [oracle_neighbor_apply, if_pos hw.1, prob_map]
    gcongr
    refine le_trans (IH w (deg_pos_of_adj hw.1.symm)) (prob_mono _ fun o ho => ?_)
    refine ⟨w, observed_nbr_adj v w hw.1.ne _, hw.2, ?_⟩
    exact Ful_mono _ _ (observedGraph_mono (observedEdges_sub_cons _ _)) j w ho
  calc (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ Wb.card * ((deg G' v : ℝ≥0∞)⁻¹ * (2/3)) := by
        have h1 : (k:ℝ≥0∞)⁻¹ ≤ Wb.card * (deg G' v : ℝ≥0∞)⁻¹ := by
          rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp; omega) (by simp)]
          calc (k:ℝ≥0∞)⁻¹ * deg G' v ≤ (k:ℝ≥0∞)⁻¹ * (k * Wb.card) := by
                gcongr; exact_mod_cast hcount
            _ = Wb.card := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp; omega) (by simp), one_mul]
        have h2 : (2:ℝ≥0∞)⁻¹ ≤ 2/3 := by
          rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
          rw [← ENNReal.toReal_le_toReal (by simp) (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])]
          rw [ENNReal.toReal_mul]; norm_num
        calc (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ (Wb.card * (deg G' v : ℝ≥0∞)⁻¹) * (2/3) := by gcongr
          _ = _ := by ring
    _ = ∑ w ∈ Wb, (deg G' v : ℝ≥0∞)⁻¹ * (2/3) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ Wb, oracle G' (Query.randomNeighbor v) (Reply.neighbor w) *
        prob ((Prog.run (oracle G') (explore s j w)).map
          fun o => (o.1, (Query.randomNeighbor v, Reply.neighbor w) :: o.2))
          (fun o => Eb ρ j v b o.2) := Finset.sum_le_sum hterm
    _ = ∑ r ∈ Wb.map ⟨Reply.neighbor, fun a b h => by cases h; rfl⟩,
          oracle G' (Query.randomNeighbor v) r *
          prob ((Prog.run (oracle G') (match r with
              | Reply.neighbor w => explore s j w
              | _ => Prog.ret ())).map
            fun o => (o.1, (Query.randomNeighbor v, r) :: o.2)) (fun o => Eb ρ j v b o.2) := by
        rw [Finset.sum_map]; rfl
    _ ≤ _ := ENNReal.sum_le_tsum _
lemma explore_bound (hdis : EdgeDisjoint C) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : (edges T.graph).card ≤ k) :
    ∀ (j : ℕ) (v : Fin n), 0 < deg (copyUnion C) v →
      2/3 ≤ prob (Prog.run (oracle (copyUnion C)) (explore (2 * k * (k + 2)) j v))
        (fun o => Ful T.graph ρ (observedGraph o.2) j v)
  | 0, v, _ => by
      simp only [Ful]
      rw [prob_true]
      rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (by simp)]; norm_num
  | j + 1, v, hv => by
      classical
      set s := 2 * k * (k + 2)
      set G' := copyUnion C
      have IH := explore_bound hdis hρ k hk1 hk j
      set NT := (Finset.univ.filter fun b => T.graph.Adj (ρ v) b)
      have hNT : NT.card ≤ k := by
        refine le_trans ?_ hk
        unfold edges
        refine Finset.card_le_card_of_injOn (fun b' => s(ρ v, b')) ?_ ?_
        · intro b' hb'
          simp only [NT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb'
          simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact hb'
        · intro x _ y _ hxy
          simp only at hxy
          rcases Sym2.eq_iff.1 hxy with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h
          · rw [← h1, h2]
      set c : ℝ≥0∞ := (k:ℝ≥0∞)⁻¹ * 2⁻¹
      have hrep : ∀ b ∈ NT, prob (Prog.run (oracle G') (explore s (j + 1) v))
          (fun o => ¬ Eb ρ j v b o.2) ≤ (1 - c) ^ s := by
        intro b hb
        simp only [NT, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hr := round_bound hdis hρ k hk1 hk s j IH v hv b hb
        have := Prog.prob_rep (oracle G') (Eb ρ j v b) (Eb_mono ρ j v b)
          (round (explore s j) v) c hr s
        show prob (Prog.run (oracle G') (Prog.rep (round (explore s j) v) s)) _ ≤ _
        rw [prob_not]
        have hle : (1 - c) ^ s ≤ 1 := pow_le_one₀ bot_le tsub_le_self
        calc 1 - prob (Prog.run (oracle G') (Prog.rep (round (explore s j) v) s))
              (fun o => Eb ρ j v b o.2) ≤ 1 - (1 - (1 - c) ^ s) := tsub_le_tsub_left this _
          _ = (1 - c) ^ s := ENNReal.sub_sub_cancel ENNReal.one_ne_top hle
      have hfail : prob (Prog.run (oracle G') (explore s (j + 1) v))
          (fun o => ¬ Ful T.graph ρ (observedGraph o.2) (j + 1) v) ≤ 1/3 := by
        calc _ ≤ prob (Prog.run (oracle G') (explore s (j + 1) v))
              (fun o => ∃ b ∈ NT, ¬ Eb ρ j v b o.2) := by
              apply prob_mono; intro o ho
              simp only [Ful, not_forall] at ho
              obtain ⟨b, hb, hno⟩ := ho
              exact ⟨b, by simp [NT, hb], hno⟩
          _ ≤ ∑ b ∈ NT, prob (Prog.run (oracle G') (explore s (j + 1) v))
              (fun o => ¬ Eb ρ j v b o.2) := prob_exists_finset_le _ _ _
          _ ≤ ∑ b ∈ NT, (1 - c) ^ s := Finset.sum_le_sum hrep
          _ = NT.card * (1 - c) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ k * (1 - c) ^ s := by gcongr
          _ ≤ 1/3 := ennreal_bound k hk1
      rw [prob_not] at hfail
      exact two_thirds_of _ hfail (prob_le_one _ _)
end Analysis
theorem _root_.WeakGraphOracles.OneSided.W8.tree_discovery (k : ℕ) (hk : 1 ≤ k) :
    ∃ (p : ∀ n, Prog (Query n) (Reply n) Unit) (d : ℕ), (∀ n, (p n).Bounded d) ∧
      ∀ (n : ℕ) (T : Pattern), T.graph.IsTree → (edges T.graph).card ≤ k →
        ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)), C.Nonempty →
          EdgeDisjoint C → RolePreserving C →
          (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (p n))
            (fun o => Nonempty (Appearance T (observedGraph o.2))) := by
  refine ⟨fun n => prog (2 * k * (k + 2)) k n, B (2 * k * (k + 2)) k + 1,
    fun n => prog_bounded _ _ _, ?_⟩
  intro n T hT hTk G C hC hdis hrp
  obtain ⟨ρ, hρ⟩ := hrp
  obtain ⟨c0, hc0⟩ := hC
  have hord : (edges T.graph).card + 1 = T.order := by
    classical
    unfold edges
    have := hT.card_edgeFinset
    simpa using this
  by_cases he : (edges T.graph).card = 0
  · have hall : ∀ o : Unit × List (Query n × Reply n),
        Nonempty (Appearance T (observedGraph o.2)) := by
      intro o
      refine ⟨⟨⟨fun a => c0 a, fun {a b} hab => ?_⟩, c0.injective⟩⟩
      exfalso
      have hm : s(a, b) ∈ edges T.graph := by
        classical
        unfold edges
        simp [hab]
      rw [Finset.card_eq_zero.1 he] at hm
      simp at hm
    calc (2 : ℝ≥0∞) / 3 ≤ 1 := by
          rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num
      _ = prob (Prog.run (oracle (copyUnion C)) (prog (2 * k * (k + 2)) k n)) (fun _ => True) :=
          (prob_true _).symm
      _ ≤ _ := prob_mono _ fun o _ => hall o
  · 
    have hedge : ∃ a b, T.graph.Adj a b := by
      classical
      obtain ⟨e, he'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero he)
      unfold edges at he'
      induction e using Sym2.ind with
      | h a b => exact ⟨a, b, by simpa using he'⟩
    obtain ⟨a0, b0, hab0⟩ := hedge
    have hG'adj := copyUnion_adj_of C c0 hc0 a0 b0 hab0
    show (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (prog (2 * k * (k + 2)) k n)) _
    unfold prog
    rw [Prog.run_ask]
    apply prob_bind_ge
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := oracle_support _ _ r hr
    cases r with
    | edge u w =>
        have hadj := (h1 u w rfl).2
        rw [prob_map]
        refine le_trans (explore_bound hdis hρ k hk hTk k u (deg_pos_of_adj hadj))
          (prob_mono _ fun o ho => ?_)
        exact appearance_of_Ful T.graph ρ _ hT k (by omega) u
          (Ful_mono _ _ (observedGraph_mono (observedEdges_sub_cons _ _)) k u ho)
    | noEdge =>
        exfalso
        have := (h4 rfl).2
        rw [this] at hG'adj
        exact hG'adj
    | isolated =>
        obtain ⟨v, hv, _⟩ := h3 rfl
        cases hv
    | neighbor w =>
        obtain ⟨v, hv, _⟩ := h2 w rfl
        cases hv
end Tree
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Glue
open scoped ENNReal
lemma copyEdges_subset {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G) :
    copyEdges c ⊆ edges G := by
  classical
  unfold copyEdges
  convert Finset.filter_subset _ _
lemma mem_edges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ edges G ↔ e ∈ G.edgeSet := by
  classical
  unfold edges
  simp
lemma copyUnion_le {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance H G)) :
    copyUnion C ≤ G := by
  intro u v huv
  unfold copyUnion at huv
  rw [SimpleGraph.fromEdgeSet_adj] at huv
  obtain ⟨⟨c, -, hc⟩, -⟩ := huv
  have := copyEdges_subset c hc
  rwa [mem_edges, SimpleGraph.mem_edgeSet] at this
lemma copyUnion_adj {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance H G))
    (u v : Fin n) : (copyUnion C).Adj u v ↔ ∃ c ∈ C, s(u, v) ∈ copyEdges c := by
  unfold copyUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨c, hc, he⟩
    refine ⟨⟨c, hc, he⟩, ?_⟩
    have := copyEdges_subset c he
    rw [mem_edges, SimpleGraph.mem_edgeSet] at this
    exact this.ne
lemma edges_card_mono {n : ℕ} {G G' : SimpleGraph (Fin n)} (h : G ≤ G') :
    (edges G).card ≤ (edges G').card := by
  classical
  apply Finset.card_le_card
  intro e he
  rw [mem_edges] at he ⊢
  exact SimpleGraph.edgeSet_mono h he
lemma edgeDisjoint_subset {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    {C C' : Finset (Appearance H G)} (h : C' ⊆ C) (hC : EdgeDisjoint C) : EdgeDisjoint C' :=
  fun c hc d hd hcd => hC c (h hc) d (h hd) hcd
lemma rolePreserving_subset {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    {C C' : Finset (Appearance H G)} (h : C' ⊆ C) (hC : RolePreserving C) : RolePreserving C' := by
  obtain ⟨ρ, hρ⟩ := hC
  exact ⟨ρ, fun c hc a => hρ c (h hc) a⟩
lemma card_le_edges_copyUnion {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    (hH : 0 < (edges H.graph).card) (C : Finset (Appearance H G)) (hC : EdgeDisjoint C) :
    C.card ≤ (edges (copyUnion C)).card := by
  classical
  obtain ⟨e0, he0⟩ := Finset.card_pos.1 hH
  rw [mem_edges] at he0
  induction e0 using Sym2.ind with
  | _ a b =>
  rw [SimpleGraph.mem_edgeSet] at he0
  let f : Appearance H G → Sym2 (Fin n) := fun c => s(c a, c b)
  have hf : ∀ c ∈ C, f c ∈ copyEdges c := by
    intro c hc
    rw [mem_copyEdges]
    exact ⟨a, b, he0, rfl⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro c hc
    have := hf c hc
    rw [Finset.mem_coe, mem_edges]
    rw [SimpleGraph.mem_edgeSet, copyUnion_adj]
    exact ⟨c, hc, this⟩
  · intro c hc d hd hcd
    by_contra hne
    have := hC c hc d hd hne
    exact Finset.disjoint_left.1 this (hf c hc) (by rw [show f c = f d from hcd]; exact hf d hd)
lemma deg_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.neighborSet v).ncard = deg G v := by
  classical
  unfold deg
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborSet]
lemma deg_mono {n : ℕ} {G G' : SimpleGraph (Fin n)} (h : G ≤ G') (v : Fin n) :
    deg G v ≤ deg G' v := by
  classical
  unfold deg
  apply Finset.card_le_card
  intro w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hw => h hw
lemma sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v, deg G v = 2 * (edges G).card := by
  classical
  have h1 : ∀ v, deg G v = G.degree v := by
    intro v
    unfold deg
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  simp only [h1]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  congr 2
noncomputable def liftCopy {n : ℕ} {H : Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (c : Appearance H G) : Appearance H G' :=
  (SimpleGraph.Copy.ofLE G G' h).comp c
lemma liftCopy_apply {n : ℕ} {H : Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (c : Appearance H G) (a : Fin H.order) : liftCopy h c a = c a := rfl
lemma copyEdges_liftCopy {n : ℕ} {H : Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (c : Appearance H G) : copyEdges (liftCopy h c) = copyEdges c := by
  ext e
  rw [mem_copyEdges, mem_copyEdges]
  rfl
lemma liftCopy_injective {n : ℕ} {H : Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G') :
    Function.Injective (liftCopy (H := H) h) := by
  intro c d hcd
  apply SimpleGraph.Copy.ext
  intro a
  have := congrArg (fun x : Appearance H G' => x a) hcd
  simpa [liftCopy_apply] using this
lemma Disc_of_copy {n : ℕ} {F : Finset Pattern} {H : Pattern} (hH : H ∈ F)
    {G : SimpleGraph (Fin n)} (c : Appearance H G) : Disc F G := ⟨H, hH, ⟨c⟩⟩
lemma tree_order_le {T : Pattern} (hT : T.graph.IsTree) (k : ℕ) (hk : (edges T.graph).card ≤ k) :
    T.order ≤ k + 1 := by
  classical
  have h := hT.card_edgeFinset
  rw [Fintype.card_fin] at h
  have : (edges T.graph).card = T.graph.edgeFinset.card := by
    unfold edges
    congr 1
  omega
open Prog in
theorem tree_pipe (F : Finset Pattern) (k : ℕ)
    (pT : ∀ n, Prog (Query n) (Reply n) Unit) (dT : ℕ) (hbT : ∀ n, (pT n).Bounded dT)
    (hT : ∀ (n : ℕ) (T : Pattern), T.graph.IsTree → (edges T.graph).card ≤ k →
        ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)), C.Nonempty →
          EdgeDisjoint C → RolePreserving C →
          (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (pT n))
            (fun o => Nonempty (Appearance T (observedGraph o.2))))
    (δ : ℝ) (hδ : 0 < δ)
    {n : ℕ} (G : SimpleGraph (Fin n)) (T : Pattern) (hTF : T ∈ F) (hTt : T.graph.IsTree)
    (hTk : (edges T.graph).card ≤ k) (hT1 : 0 < (edges T.graph).card)
    (C : Finset (Appearance T G)) (hdis : EdgeDisjoint C) (hsize : δ * (edges G).card ≤ C.card)
    (hE : 0 < (edges G).card) :
    ENNReal.ofReal ((δ / (k + 1 : ℝ) ^ (k + 1) / 4 / 2) ^ dT) * (2 / 3) ≤
      prob (Prog.run (oracle G) (pretend (pT n))) (fun o => Disc F (observedGraph o.2)) := by
  classical
  have hr : T.order ≤ k + 1 := tree_order_le hTt k hTk
  have hr0 : 0 < T.order := by
    have := hTt.1.nonempty
    exact Fin.pos_iff_nonempty.2 this
  obtain ⟨C1, hC1, hrp, hcard1⟩ := role_pres T hr0 G C
  set β : ℝ := δ / (k + 1 : ℝ) ^ (k + 1) with hβdef
  have hβ : 0 < β := by positivity
  have hrr : (T.order : ℝ) ^ T.order ≤ (k + 1 : ℝ) ^ (k + 1) := by
    have hr' : (T.order : ℝ) ≤ k + 1 := by exact_mod_cast hr
    calc (T.order : ℝ) ^ T.order ≤ (k + 1 : ℝ) ^ T.order :=
          pow_le_pow_left₀ (by positivity) hr' _
      _ ≤ (k + 1 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) hr
  have hEpos : (0 : ℝ) < (edges G).card := by exact_mod_cast hE
  have hsize1 : β * (edges G).card ≤ C1.card := by
    have h1 : δ * (edges G).card ≤ (k + 1 : ℝ) ^ (k + 1) * C1.card :=
      le_trans hsize (le_trans hcard1 (mul_le_mul_of_nonneg_right hrr (by positivity)))
    have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ (k + 1) := by positivity
    rw [hβdef, div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  have hdis1 := edgeDisjoint_subset hC1 hdis
  obtain ⟨C2, hC2, hcard2, hdeg2⟩ := clean T G C1 hdis1 β hβ
  have hcard2' : β / 2 * (edges G).card ≤ C2.card := by linarith
  have hC2ne : C2.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < C2.card := lt_of_lt_of_le (by positivity) hcard2'
    exact_mod_cast this
  have hdis2 := edgeDisjoint_subset hC2 hdis1
  have hle : copyUnion C2 ≤ G := copyUnion_le C2
  have hE2 : (C2.card : ℝ) ≤ (edges (copyUnion C2)).card := by
    exact_mod_cast card_le_edges_copyUnion hT1 C2 hdis2
  have hE2G : ((edges (copyUnion C2)).card : ℝ) ≤ (edges G).card := by
    exact_mod_cast edges_card_mono hle
  have hβ2 : β ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have : 1 * ((edges G).card : ℝ) < β / 2 * (edges G).card := by
      apply mul_lt_mul_of_pos_right _ hEpos
      linarith
    linarith
  have ha1 : β / 4 ≤ 1 := by linarith
  have htree := hT n T hTt hTk G C2 hC2ne hdis2 (rolePreserving_subset hC2 hrp)
  have htr := transfer G (copyUnion C2) hle (β / 4) (by positivity) ha1 hdeg2
    (by nlinarith) (pT n) dT (hbT n)
    (fun S => Nonempty (Appearance T (SimpleGraph.fromEdgeSet S)))
  calc ENNReal.ofReal ((β / 4 / 2) ^ dT) * (2 / 3)
      ≤ ENNReal.ofReal ((β / 4 / 2) ^ dT) * prob (Prog.run (oracle (copyUnion C2)) (pT n))
          (fun o => Nonempty (Appearance T (observedGraph o.2))) := by gcongr
    _ ≤ _ := htr
    _ ≤ _ := prob_mono _ (fun o ho => by
        obtain ⟨c⟩ := ho
        exact ⟨T, hTF, ⟨c⟩⟩)
theorem round_bound (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (hk : 1 ≤ k)
    (T : Pattern) (hTF : T ∈ F) (hTt : T.graph.IsTree) (ε : ℝ) (hε : 0 < ε)
    (pT : ∀ n, Prog (Query n) (Reply n) Unit) (dT : ℕ) (hbT : ∀ n, (pT n).Bounded dT)
    (hT : ∀ (n : ℕ) (T : Pattern), T.graph.IsTree → (edges T.graph).card ≤ k →
        ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)), C.Nonempty →
          EdgeDisjoint C → RolePreserving C →
          (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (pT n))
            (fun o => Nonempty (Appearance T (observedGraph o.2))))
    (h0 : ℕ) (hh0 : 8 * k / (ε / ((F.card : ℝ) * k)) ≤ h0)
    (p2 : ∀ n, Prog (Query n) (Reply n) Unit) (d2 : ℕ) (c2 : ℝ≥0∞)
    (hb2 : ∀ n, (p2 n).Bounded d2)
    (h2 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : Pattern), H ∈ F → ¬ H.graph.IsTree →
        ∀ (C : Finset (Appearance H G)), C.Nonempty → EdgeDisjoint C →
          HadwigerConj.IsDegenerate (copyUnion C) h0 →
          c2 ≤ prob (Prog.run (oracle (copyUnion C)) (p2 n))
            (fun o => Disc F (observedGraph o.2)))
    {n : ℕ} (G : SimpleGraph (Fin n)) (hfar : EdgeFar F ε G) :
    min (ENNReal.ofReal ((ε / ((F.card : ℝ) * k) / (4 * k) / (k + 1 : ℝ) ^ (k + 1) / 4 / 2) ^ dT)
          * (2 / 3))
        (ENNReal.ofReal ((ε / ((F.card : ℝ) * k) / 2 / 4 / 2) ^ d2) * c2) ≤
      prob (Prog.run (oracle G) ((pretend (pT n)).seq (pretend (p2 n))))
        (fun o => Disc F (observedGraph o.2)) := by
  classical
  set ε' : ℝ := ε / ((F.card : ℝ) * k) with hε'def
  obtain ⟨H, hHF, C, hdis, hsize⟩ := forbidden_copy_packing' F k hF G ε hε hfar
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 ⟨T, hTF⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hε' : 0 < ε' := by positivity
  have hδpos : 0 < ε' / (4 * k) := div_pos hε' (by linarith)
  have hsize' : ε' * (edges G).card ≤ C.card := by
    rw [hε'def, div_mul_eq_mul_div]; exact hsize
  have hE : 0 < (edges G).card := by
    by_contra h
    have h0' : (edges G).card = 0 := by omega
    have := deletionDistance_le_card F k hF G
    rw [h0'] at this
    unfold EdgeFar at hfar
    have hz : deletionDistance F G = 0 := by simpa using this
    rw [hz] at hfar
    exact absurd hfar ENNReal.not_lt_zero
  have hEpos : (0 : ℝ) < (edges G).card := by exact_mod_cast hE
  obtain ⟨-, hH1⟩ := (hF H hHF).1
  have hHk := (hF H hHF).2
  have hCE : (C.card : ℝ) ≤ (edges G).card := by
    have h1 := card_le_edges_copyUnion hH1 C hdis
    have h2 := edges_card_mono (copyUnion_le C)
    exact_mod_cast h1.trans h2
  have hε'1 : ε' ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have : 1 * ((edges G).card : ℝ) < ε' * (edges G).card := mul_lt_mul_of_pos_right hcon hEpos
    linarith
  have hT1 : 0 < (edges T.graph).card := (hF T hTF).1.2
  have hTk : (edges T.graph).card ≤ k := (hF T hTF).2
  by_cases hHt : H.graph.IsTree
  · 
    have hδ : ε' / (4 * k) * (edges G).card ≤ C.card := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : ε' / (4 * k) ≤ ε' := div_le_self hε'.le (by linarith)
      nlinarith
    have := tree_pipe F k pT dT hbT hT (ε' / (4 * k)) hδpos G H hHF hHt hHk hH1 C hdis
      hδ hE
    exact le_trans (min_le_left _ _)
      (le_trans this (Prog.prob_seq_left _ _ (monoEvent_disc F) _ _))
  · let heavy : Appearance H G → Prop := fun c => ∃ e ∈ copyEdges c, ∀ v ∈ e, h0 ≤ deg G v
    set Ch := C.filter heavy with hChdef
    set Cl := C.filter (fun c => ¬ heavy c) with hCldef
    have hsum : Ch.card + Cl.card = C.card := Finset.card_filter_add_card_filter_not _
    by_cases hcase : C.card ≤ 2 * Ch.card
    · 
      have hch : ∀ c ∈ Ch, ∃ e ∈ copyEdges c, ∀ v ∈ e, h0 ≤ deg G v :=
        fun c hc => (Finset.mem_filter.1 hc).2
      have : Nonempty (Sym2 (Fin n)) := by
        obtain ⟨e, -⟩ := Finset.card_pos.1 hE
        exact ⟨e⟩
      choose! f hf1 hf2 using hch
      set Eh := Ch.image f with hEhdef
      have hinj : Set.InjOn f Ch := by
        intro c hc d hd hcd
        by_contra hne
        have := hdis c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1 hne
        exact Finset.disjoint_left.1 this (hf1 c hc) (by rw [hcd]; exact hf1 d hd)
      have hEh : Eh.card = Ch.card := Finset.card_image_of_injOn hinj
      have hEhG : ∀ e ∈ Eh, e ∈ edges G := by
        intro e he
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
        exact copyEdges_subset c (hf1 c hc)
      set Gh := SimpleGraph.fromEdgeSet (Eh : Set (Sym2 (Fin n))) with hGhdef
      have hGhG : Gh ≤ G := by
        intro u v huv
        rw [hGhdef, SimpleGraph.fromEdgeSet_adj] at huv
        have := hEhG _ huv.1
        rwa [mem_edges, SimpleGraph.mem_edgeSet] at this
      have hedgesGh : (edges Gh).card = Eh.card := by
        congr 1
        ext e
        rw [mem_edges, hGhdef, SimpleGraph.edgeSet_fromEdgeSet]
        constructor
        · rintro ⟨h1, -⟩
          exact h1
        · intro h1
          refine ⟨h1, ?_⟩
          have := hEhG e h1
          rw [mem_edges] at this
          exact G.not_isDiag_of_mem_edgeSet this
      set U := Finset.univ.filter (fun v => h0 ≤ deg G v) with hUdef
      have hU : ∀ v w, Gh.Adj v w → v ∈ U := by
        intro v w hvw
        rw [hGhdef, SimpleGraph.fromEdgeSet_adj] at hvw
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 hvw.1
        have := hf2 c hc v (by rw [hce]; exact Sym2.mem_mk_left v w)
        simpa [hUdef] using this
      have hUcard : U.card * h0 ≤ 2 * (edges G).card := by
        rw [← sum_deg]
        calc U.card * h0 = ∑ v ∈ U, h0 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ U, deg G v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
          _ ≤ ∑ v, deg G v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hh0pos : (0 : ℝ) < h0 := lt_of_lt_of_le (by positivity) hh0
      have hdense : 2 * k * U.card ≤ (edges Gh).card := by
        rw [hedgesGh, hEh]
        have h8 : 8 * (k : ℝ) ≤ ε' * h0 := by
          have := hh0
          rw [div_le_iff₀ hε'] at this
          linarith
        have hU' : (U.card : ℝ) * h0 ≤ 2 * (edges G).card := by exact_mod_cast hUcard
        have hC2 : (C.card : ℝ) ≤ 2 * Ch.card := by exact_mod_cast hcase
        have : (2 * k * U.card : ℝ) * h0 ≤ (Ch.card : ℝ) * h0 := by
          nlinarith
        have h' : (2 * k * U.card : ℝ) ≤ Ch.card := le_of_mul_le_mul_right this hh0pos
        exact_mod_cast h'
      obtain ⟨CT, hdisT, hsizeT⟩ := tree_packing T hTt k hT1 hTk Gh U hU hdense
      set CT' := CT.map ⟨liftCopy hGhG, liftCopy_injective hGhG⟩ with hCT'def
      have hdisT' : EdgeDisjoint CT' := by
        intro c hc d hd hcd
        obtain ⟨c0, hc0, rfl⟩ := Finset.mem_map.1 hc
        obtain ⟨d0, hd0, rfl⟩ := Finset.mem_map.1 hd
        have hne : c0 ≠ d0 := fun h => hcd (by rw [h])
        have := hdisT c0 hc0 d0 hd0 hne
        change Disjoint (copyEdges (liftCopy hGhG c0)) (copyEdges (liftCopy hGhG d0))
        rw [copyEdges_liftCopy, copyEdges_liftCopy]
        exact this
      have hsizeT' : ε' / (4 * k) * (edges G).card ≤ CT'.card := by
        rw [Finset.card_map]
        rw [hedgesGh, hEh] at hsizeT
        have hC2 : (C.card : ℝ) ≤ 2 * Ch.card := by exact_mod_cast hcase
        have : ε' / (4 * k) * (edges G).card = ε' * (edges G).card / (4 * k) := by ring
        rw [this, div_le_iff₀ (by positivity)]
        nlinarith
      have := tree_pipe F k pT dT hbT hT (ε' / (4 * k)) hδpos G T hTF hTt hTk hT1 CT'
        hdisT' hsizeT' hE
      exact le_trans (min_le_left _ _)
        (le_trans this (Prog.prob_seq_left _ _ (monoEvent_disc F) _ _))
    · 
      have hcl : (C.card : ℝ) ≤ 2 * Cl.card := by
        have : C.card ≤ 2 * Cl.card := by omega
        exact_mod_cast this
      have hdisl : EdgeDisjoint Cl := edgeDisjoint_subset (Finset.filter_subset _ C) hdis
      obtain ⟨C2, hC2, hcard2, hdeg2⟩ := clean H G Cl hdisl (ε' / 2) (by positivity)
      have hcard2' : ε' / 4 * (edges G).card ≤ C2.card := by nlinarith
      have hC2ne : C2.Nonempty := by
        rw [← Finset.card_pos]
        have : (0 : ℝ) < C2.card := lt_of_lt_of_le (by positivity) hcard2'
        exact_mod_cast this
      have hdis2 := edgeDisjoint_subset hC2 hdisl
      have hle : copyUnion C2 ≤ G := copyUnion_le C2
      have hsemi : SemiBipartite (copyUnion C2) h0 := by
        intro u v huv hheavy
        obtain ⟨c, hc, he⟩ := (copyUnion_adj C2 u v).1 huv
        have hnh : ¬ heavy c := (Finset.mem_filter.1 (hC2 hc)).2
        apply hnh
        refine ⟨s(u, v), he, ?_⟩
        intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · have := hheavy.1
          unfold Heavy at this
          rw [deg_eq_ncard] at this
          exact le_trans this (deg_mono hle _)
        · have := hheavy.2
          unfold Heavy at this
          rw [deg_eq_ncard] at this
          exact le_trans this (deg_mono hle _)
      have hdeg' := (semi_bipartite_degeneracy' (copyUnion C2) h0 hsemi).1
      have hc2 := h2 n G H hHF hHt C2 hC2ne hdis2 hdeg'
      have hE2 : (C2.card : ℝ) ≤ (edges (copyUnion C2)).card := by
        exact_mod_cast card_le_edges_copyUnion hH1 C2 hdis2
      have htr := transfer G (copyUnion C2) hle (ε' / 2 / 4) (by positivity) (by linarith)
        hdeg2 (by nlinarith) (p2 n) d2 (hb2 n)
        (fun S => Disc F (SimpleGraph.fromEdgeSet S))
      calc min _ _ ≤ ENNReal.ofReal ((ε' / 2 / 4 / 2) ^ d2) * c2 := min_le_right _ _
        _ ≤ ENNReal.ofReal ((ε' / 2 / 4 / 2) ^ d2) * prob (Prog.run (oracle (copyUnion C2)) (p2 n))
              (fun o => Disc F (observedGraph o.2)) := by gcongr
        _ ≤ _ := htr
        _ ≤ _ := Prog.prob_seq_right _ _ (monoEvent_disc F) _ _
theorem if_part_gen (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (T : Pattern)
    (hTF : T ∈ F) (hTt : T.graph.IsTree)
    (hC2 : ∀ h0 : ℕ, ∃ (p2 : ∀ n, Prog (Query n) (Reply n) Unit) (d2 : ℕ) (c2 : ℝ≥0∞), 0 < c2 ∧
      (∀ n, (p2 n).Bounded d2) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : Pattern), H ∈ F → ¬ H.graph.IsTree →
        ∀ (C : Finset (Appearance H G)), C.Nonempty → EdgeDisjoint C →
          HadwigerConj.IsDegenerate (copyUnion C) h0 →
          c2 ≤ prob (Prog.run (oracle (copyUnion C)) (p2 n))
            (fun o => Disc F (observedGraph o.2))) : GEN1Testable F := by
  classical
  have hk : 1 ≤ k := le_trans (hF T hTF).1.2 (hF T hTF).2
  intro ε hε
  obtain ⟨pT, dT, hbT, hT⟩ := tree_discovery k hk
  set ε' : ℝ := ε / ((F.card : ℝ) * k) with hε'def
  set h0 : ℕ := ⌈8 * k / ε'⌉₊ with hh0def
  obtain ⟨p2, d2, c2, hc2, hb2, h2⟩ := hC2 h0
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 ⟨T, hTF⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hε' : 0 < ε' := by positivity
  set c : ℝ≥0∞ := min (ENNReal.ofReal ((ε' / (4 * k) / (k + 1 : ℝ) ^ (k + 1) / 4 / 2) ^ dT)
          * (2 / 3))
        (ENNReal.ofReal ((ε' / 2 / 4 / 2) ^ d2) * c2) with hcdef
  have hc : 0 < c := by
    rw [hcdef, lt_min_iff]
    constructor
    · apply ENNReal.mul_pos
      · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      · norm_num
    · apply ENNReal.mul_pos
      · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      · exact hc2.ne'
  have hlt : (1 - c).toReal < 1 := by
    have h1 : 1 - c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne'
    have : (1 - c) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    calc (1 - c).toReal < (1 : ℝ≥0∞).toReal := (ENNReal.toReal_lt_toReal this ENNReal.one_ne_top).2 h1
      _ = 1 := by simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 3) hlt
  refine ⟨m * (dT + d2), fun n => ⟨tester F (((pretend (pT n)).seq (pretend (p2 n))).rep m)
    (m * (dT + d2)), ?_⟩⟩
  have hb : (((pretend (pT n)).seq (pretend (p2 n))).rep m).Bounded (m * (dT + d2)) :=
    ((hbT n).pretend.seq (hb2 n).pretend).rep m
  refine ⟨tester_valid_gen1 _ _ _, fun G _ => ⟨tester_accept_free _ _ _ hb G, fun hfar => ?_⟩⟩
  rw [tester_reject _ _ _ hb]
  have hr := round_bound F k hF hk T hTF hTt ε hε pT dT hbT hT h0 (Nat.le_ceil _) p2 d2 c2 hb2 h2
    G hfar
  have hrep := Prog.prob_rep (oracle G) _ (monoEvent_disc F) _ c hr m
  have hpow : (1 - c) ^ m ≤ ENNReal.ofReal (1 / 3) := by
    have hne : (1 - c) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    rw [← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hne), ENNReal.toReal_pow]
    exact ENNReal.ofReal_le_ofReal hm.le
  have hd : 1 - ENNReal.ofReal (1 / 3) ≤ discProb F (((pretend (pT n)).seq (pretend (p2 n))).rep m) G :=
    le_trans (tsub_le_tsub_left hpow 1) hrep
  have hne : discProb F (((pretend (pT n)).seq (pretend (p2 n))).rep m) G ≠ ⊤ := prob_ne_top _ _
  have := ENNReal.toReal_mono hne hd
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 (by norm_num)) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (by norm_num)] at this
  simp only [ENNReal.toReal_one] at this
  linarith
theorem if_part_trees (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (T : Pattern)
    (hTF : T ∈ F) (hall : ∀ H ∈ F, H.graph.IsTree) : GEN1Testable F := by
  refine if_part_gen F k hF T hTF (hall T hTF) fun h0 => ?_
  exact ⟨fun _ => Prog.ret (), 0, 1, one_pos, fun _ => Prog.Bounded.ret () 0,
    fun n G H hH hnt => absurd (hall H hH) hnt⟩
theorem empty_testable : GEN1Testable (∅ : Finset Pattern) := by
  intro ε hε
  refine ⟨0, fun n => ⟨tester ∅ (Prog.ret ()) 0, ?_⟩⟩
  have hb : (Prog.ret () : Prog (Query n) (Reply n) Unit).Bounded 0 := Prog.Bounded.ret () 0
  refine ⟨tester_valid_gen1 _ _ _, fun G _ => ⟨tester_accept_free _ _ _ hb G, fun hfar => ?_⟩⟩
  exfalso
  unfold EdgeFar at hfar
  have h0 : deletionDistance (∅ : Finset Pattern) G = 0 := by
    apply le_antisymm _ bot_le
    unfold deletionDistance
    refine iInf_le_of_le ∅ (iInf_le_of_le (Finset.empty_subset _) (iInf_le_of_le ?_ ?_))
    · intro H hH
      simp at hH
    · simp
  rw [h0] at hfar
  exact ENNReal.not_lt_zero hfar
end Glue
theorem singleton_acyclic_testability_main (H : Pattern) (hH : EligiblePattern H) :
    GEN1Testable {H} ↔ H.graph.IsAcyclic := by
  have hF : AdmissibleFamily {H} (edges H.graph).card := by
    intro H' hH'
    rw [Finset.mem_singleton] at hH'
    subst hH'
    exact ⟨hH, le_rfl⟩
  constructor
  · intro hG
    by_contra hac
    refine no_tree {H} _ hF (Finset.singleton_nonempty H) ?_ hG
    intro T hT htree
    rw [Finset.mem_singleton] at hT
    subst hT
    exact hac htree.isAcyclic
  · intro hac
    have htree : H.graph.IsTree := ⟨hH.1, hac⟩
    refine Glue.if_part_trees {H} _ hF H (Finset.mem_singleton_self H) ?_
    intro T hT
    rw [Finset.mem_singleton] at hT
    subst hT
    exact htree
end W8
end WeakGraphOracles.OneSided
open WeakGraphOracles.OneSided in
theorem solution (H : Pattern) (hH : EligiblePattern H) :
    GEN1Testable {H} ↔ H.graph.IsAcyclic :=
  WeakGraphOracles.OneSided.W8.singleton_acyclic_testability_main H hH
