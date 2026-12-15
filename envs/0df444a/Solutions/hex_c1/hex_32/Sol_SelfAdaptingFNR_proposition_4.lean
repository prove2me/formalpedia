-- Prove2me | solution 1 for SelfAdaptingFNR.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:38:54.766953+00:00
-- url     : https://prove2.me/submissions/abfe27de-9884-44f9-a0bb-9ddd23f8cbea

import Mathlib
import Definitions.hex_c7.hex_e1.Def_SelfAdaptingFNR_valueFunction
import Definitions.hex_23.hex_14.Def_SelfAdaptingFNR_FNR
import Definitions.hex_8b.hex_02.Def_SelfAdaptingFNR_DLP

open scoped Classical


namespace FlowDec

abbrev Q (n : ℕ) (V : Fin (n + 1) → Type) (S A : Fin n → Type) : Type :=
  ((i : Fin (n + 1)) → V i) × ((j : Fin n) → S j) × ((j : Fin n) → A j)

def qcons {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0)
    (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ)) : Q (n + 1) V S A :=
  (Fin.cons v q.1, Fin.cons s q.2.1, Fin.cons a q.2.2)

def qEquiv {n : ℕ} (V : Fin (n + 2) → Type) (S A : Fin (n + 1) → Type) :
    (V 0 × S 0 × A 0) × Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ) ≃
      Q (n + 1) V S A where
  toFun p := qcons p.1.1 p.1.2.1 p.1.2.2 p.2
  invFun q := ((q.1 0, q.2.1 0, q.2.2 0), (Fin.tail q.1, Fin.tail q.2.1, Fin.tail q.2.2))
  left_inv p := by simp [qcons]
  right_inv q := by simp [qcons]

lemma sum_Q_succ {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    [∀ i, Fintype (V i)] [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]
    (F : Q (n + 1) V S A → ℝ) :
    ∑ q, F q = ∑ v, ∑ s, ∑ a, ∑ q', F (qcons v s a q') := by
  rw [← Fintype.sum_equiv (qEquiv V S A) (fun p => F (qcons p.1.1 p.1.2.1 p.1.2.2 p.2)) F
    (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

lemma sum_Q_zero {V : Fin 1 → Type} {S A : Fin 0 → Type}
    [∀ i, Fintype (V i)] [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]
    (F : Q 0 V S A → ℝ) :
    ∑ q, F q = ∑ v : V 0, F (Fin.cons v (fun i => i.elim0), fun j => j.elim0, fun j => j.elim0) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ f : ((i : Fin 1) → V i) → ℝ, ∑ x, f x = ∑ v : V 0, f (Fin.cons v (fun i => i.elim0)) := by
    intro f
    rw [← Fintype.sum_equiv (Fin.consEquiv V) (fun p => f (Fin.cons p.1 p.2)) f (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_unique]
    congr 2
  rw [h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_eq_single ((fun j => j.elim0, fun j => j.elim0) :
      ((j : Fin 0) → S j) × ((j : Fin 0) → A j))
    (fun x hx => absurd (Prod.ext (funext fun j => j.elim0) (funext fun j => j.elim0)) hx)]

@[simp] lemma qcons_1_zero {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ)) :
    (qcons v s a q).1 0 = v := rfl
@[simp] lemma qcons_21_zero {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ)) :
    (qcons v s a q).2.1 0 = s := rfl
@[simp] lemma qcons_22_zero {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ)) :
    (qcons v s a q).2.2 0 = a := rfl
@[simp] lemma qcons_1_succ {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ))
    (i : Fin (n + 1)) : (qcons v s a q).1 i.succ = q.1 i := by simp [qcons]
@[simp] lemma qcons_21_succ {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ))
    (i : Fin n) : (qcons v s a q).2.1 i.succ = q.2.1 i := by simp [qcons]
@[simp] lemma qcons_22_succ {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ))
    (i : Fin n) : (qcons v s a q).2.2 i.succ = q.2.2 i := by simp [qcons]

lemma swap4 {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (f : X → Y → Z → W → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ w, ∑ x, ∑ y, ∑ z, f x y z w := by
  calc ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ x, ∑ y, ∑ w, ∑ z, f x y z w :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x, ∑ w, ∑ y, ∑ z, f x y z w := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma single_le_sum3 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (g : X → Y → Z → ℝ)
    (hg : ∀ x y z, 0 ≤ g x y z) (x y z) : g x y z ≤ ∑ x, ∑ y, ∑ z, g x y z := by
  calc g x y z ≤ ∑ z, g x y z :=
        Finset.single_le_sum (f := fun z => g x y z) (fun z _ => hg x y z) (Finset.mem_univ z)
    _ ≤ ∑ y, ∑ z, g x y z :=
        Finset.single_le_sum (f := fun y => ∑ z, g x y z)
          (fun y _ => Finset.sum_nonneg fun z _ => hg x y z) (Finset.mem_univ y)
    _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, ∑ z, g x y z)
          (fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => hg x y z)
          (Finset.mem_univ x)

theorem decomp : ∀ (n : ℕ) (V : Fin (n + 1) → Type) [∀ i, Fintype (V i)]
    (S A : Fin n → Type) [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]
    (succ : (j : Fin n) → V j.castSucc → S j → A j → Option (V j.succ))
    (y : (j : Fin n) → V j.castSucc → S j → A j → ℝ) (m : V 0 → ℝ),
    (∀ j v s a w, succ j v s a = some w → 0 ≤ y j v s a) →
    (∀ v, 0 ≤ m v) →
    (∀ (h : 0 < n) (v : V 0), m v =
      ∑ s, ∑ a, if (succ ⟨0, h⟩ v s a).isSome then y ⟨0, h⟩ v s a else 0) →
    (∀ (j : Fin n) (hj : (j : ℕ) + 1 < n) (w : V j.succ),
      ∑ s, ∑ a, (if (succ ⟨j + 1, hj⟩ w s a).isSome then y ⟨j + 1, hj⟩ w s a else 0) =
        ∑ v, ∑ s, ∑ a, if succ j v s a = some w then y j v s a else 0) →
    ∃ α : Q n V S A → ℝ, (∀ q, 0 ≤ α q) ∧
      (∀ q, α q ≠ 0 → ∀ j, succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ)) ∧
      (∀ v, ∑ q, (if q.1 0 = v then α q else 0) = m v) ∧
      (∀ j v s a w, succ j v s a = some w →
        y j v s a = ∑ q, if (q.1 j.castSucc = v ∧ q.2.1 j = s ∧ q.2.2 j = a) then α q else 0) := by
  intro n
  induction n with
  | zero =>
    intro V _ S A _ _ succ y m hy hm h0 hc
    refine ⟨fun q => m (q.1 0), fun q => hm _, fun q _ j => j.elim0, fun v => ?_,
      fun j => j.elim0⟩
    rw [sum_Q_zero]
    simp
  | succ n ih =>
    intro V _ S A _ _ succ y m hy hm h0 hc
    let m' : V (Fin.succ 0) → ℝ := fun w =>
      ∑ v, ∑ s, ∑ a, if succ 0 v s a = some w then y 0 v s a else 0
    have hg : ∀ w v s a, 0 ≤ (if succ 0 v s a = some w then y 0 v s a else 0) := by
      intro w v s a; split_ifs with h
      · exact hy _ _ _ _ _ h
      · exact le_rfl
    have hm' : ∀ w, 0 ≤ m' w := fun w =>
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => hg w v s a
    have hyle : ∀ v s a w, succ 0 v s a = some w → y 0 v s a ≤ m' w := by
      intro v s a w h
      have := single_le_sum3 (fun v s a => if succ 0 v s a = some w then y 0 v s a else 0)
        (fun v s a => hg w v s a) v s a
      calc y 0 v s a = (if succ 0 v s a = some w then y 0 v s a else 0) := by rw [if_pos h]
        _ ≤ m' w := this
    obtain ⟨α', hα'0, hα'v, hα'm, hα'y⟩ := ih (fun i => V i.succ) (fun j => S j.succ)
      (fun j => A j.succ) (fun j v s a => succ j.succ v s a) (fun j => y j.succ) m'
      (fun j v s a w h => hy _ _ _ _ _ h) hm'
      (fun h w => (hc 0 (by simp; omega) w).symm)
      (fun j hj w => hc j.succ (by simp; omega) w)
    let F : V 0 → S 0 → A 0 → Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ) → ℝ :=
      fun v s a q' => y 0 v s a / m' (q'.1 0) * α' q' *
        (if succ 0 v s a = some (q'.1 0) then 1 else 0)
    let α : Q (n + 1) V S A → ℝ := fun q =>
      F (q.1 0) (q.2.1 0) (q.2.2 0) (Fin.tail q.1, Fin.tail q.2.1, Fin.tail q.2.2)
    have hαc : ∀ v s a q', α (qcons v s a q') = F v s a q' := by
      intro v s a q'; simp [α, qcons]
    have hdiv : ∀ v s a w, succ 0 v s a = some w → y 0 v s a / m' w * m' w = y 0 v s a := by
      intro v s a w h
      by_cases hw : m' w = 0
      · have : y 0 v s a = 0 := le_antisymm (hw ▸ hyle v s a w h) (hy _ _ _ _ _ h)
        simp [this]
      · exact div_mul_cancel₀ _ hw
    have hzero : ∀ q', m' (q'.1 0) = 0 → α' q' = 0 := by
      intro q' h
      have hs := hα'm (q'.1 0)
      rw [h] at hs
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by
        split_ifs
        · exact hα'0 q
        · exact le_rfl)).1 hs q' (Finset.mem_univ _)
      rwa [if_pos rfl] at this
    -- arc sum at layer 0 for fixed v s a
    have hF : ∀ v s a, ∑ q', F v s a q' =
        if (succ 0 v s a).isSome then y 0 v s a else 0 := by
      intro v s a
      cases hsa : succ 0 v s a with
      | none => simp [F, hsa]
      | some w =>
        simp only [F, hsa, Option.isSome_some, if_true]
        have : ∀ q' : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ),
            y 0 v s a / m' (q'.1 0) * α' q' * (if some w = some (q'.1 0) then 1 else 0) =
              y 0 v s a / m' w * (if q'.1 0 = w then α' q' else 0) := by
          intro q'
          by_cases hq : q'.1 0 = w
          · rw [if_pos (by rw [hq]), if_pos hq, hq]; ring
          · have : ¬ (some w = some (q'.1 0)) := fun h => hq (Option.some_injective _ h).symm
            rw [if_neg this, if_neg hq]; ring
        rw [Finset.sum_congr rfl fun q' _ => this q', ← Finset.mul_sum, hα'm w, hdiv v s a w hsa]
    refine ⟨α, fun q => ?_, fun q hq j => ?_, fun v => ?_, fun j => ?_⟩
    · simp only [α, F]
      split_ifs with h
      · exact mul_nonneg (mul_nonneg (div_nonneg (hy _ _ _ _ _ h) (hm' _)) (hα'0 _)) zero_le_one
      · simp
    · simp only [α, F] at hq
      refine Fin.cases ?_ (fun k => ?_) j
      · split_ifs at hq with h'
        · exact h'
        · simp at hq
      · have h1 : α' (Fin.tail q.1, Fin.tail q.2.1, Fin.tail q.2.2) ≠ 0 := by
          intro h; apply hq; rw [h]; simp
        exact hα'v _ h1 k
    · rw [sum_Q_succ]
      simp only [qcons_1_zero, hαc]
      rw [Fintype.sum_eq_single v (fun b hb => by simp [hb])]
      simp only [if_pos rfl]
      rw [h0 (by omega) v]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => hF v s a
    · refine Fin.cases ?_ (fun k => ?_) j
      · show ∀ (v : V 0) (s : S 0) (a : A 0) (w : V (Fin.succ 0)), succ 0 v s a = some w →
          y 0 v s a = ∑ q, if (q.1 0 = v ∧ q.2.1 0 = s ∧ q.2.2 0 = a) then α q else 0
        intro v s a w hw
        rw [sum_Q_succ]
        simp only [qcons_1_zero, qcons_21_zero, qcons_22_zero, hαc]
        rw [Fintype.sum_eq_single v (fun b hb => by simp [hb])]
        rw [Fintype.sum_eq_single s (fun b hb => by simp [hb])]
        rw [Fintype.sum_eq_single a (fun b hb => by simp [hb])]
        simp only [if_pos (show v = v ∧ s = s ∧ a = a from ⟨rfl, rfl, rfl⟩), and_self, if_true]
        rw [hF v s a, hw]; rfl
      · intro v s a w hw
        show y k.succ v s a = ∑ q, if (q.1 (Fin.succ (Fin.castSucc k)) = v ∧ q.2.1 k.succ = s ∧
          q.2.2 k.succ = a) then α q else 0
        rw [sum_Q_succ]
        simp only [qcons_1_succ, qcons_21_succ, qcons_22_succ, hαc]
        have : ∀ v' s' a' q', (if (q'.1 k.castSucc = v ∧ q'.2.1 k = s ∧ q'.2.2 k = a) then
            F v' s' a' q' else 0) =
            (if (q'.1 k.castSucc = v ∧ q'.2.1 k = s ∧ q'.2.2 k = a) then α' q' else 0) *
              ((if succ 0 v' s' a' = some (q'.1 0) then y 0 v' s' a' else 0) / m' (q'.1 0)) := by
          intro v' s' a' q'
          simp only [F]
          split_ifs <;> ring
        simp only [this]
        rw [swap4]
        simp only [← Finset.mul_sum, ← Finset.sum_div]
        rw [hα'y k v s a w hw]
        refine Finset.sum_congr rfl fun q' _ => ?_
        show _ = _ * (m' (q'.1 0) / m' (q'.1 0))
        by_cases h0' : m' (q'.1 0) = 0
        · simp [hzero q' h0']
        · rw [div_self h0', mul_one]

end FlowDec

namespace ECAux
open SelfAdaptingFNR
variable {J K T : ℕ}

lemma flow_mass (M : WDP J K T) (x : M.FlowVar) (hx : M.FlowConstraints x) :
    ∀ t, t < T → ∀ j, ∑ s : M.S t j, ∑ a ∈ M.A t j s, x t j s a = 1 := by
  intro t
  induction t with
  | zero =>
    intro hT j
    rw [Fintype.sum_eq_single (M.s0 j) (fun s hs => absurd (M.S0_singleton j s) hs)]
    exact hx.1 hT j
  | succ t ih =>
    intro ht j
    rw [Finset.sum_congr rfl fun s _ => hx.2.1 t ht j s, Finset.sum_comm]
    rw [← ih (by omega) j]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' ha' => ?_
    rw [← Finset.sum_mul, M.P_sum_one t j s' a' ha', one_mul]

lemma sum_A_univ (M : WDP J K T) (t : ℕ) (j : Fin J) (s : M.S t j) (f : M.Act t j → ℝ)
    (hf : ∀ a, f a ≠ 0 → a ∈ M.A t j s) : ∑ a ∈ M.A t j s, f a = ∑ a, f a := by
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  by_contra h; exact ha (hf a h)

lemma ite_aux (c c' : Prop) [Decidable c] [Decidable c'] (r : ℝ) (h : c ↔ c') :
    (if c then r else 0) = r * (if c' then 1 else 0) := by
  by_cases hc : c
  · simp [hc, h.1 hc]
  · simp [hc, mt h.2 hc]

lemma path_sum {M : WDP J K T} {t : ℕ} (N : LayeredNetwork M t)
    (g : FlowDec.Q J N.V (M.S t) (M.Act t) → ℝ)
    (hg : ∀ q, g q ≠ 0 → ∀ j, N.succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ)) :
    ∑ p : N.Path, g p.1 = ∑ q, g q := by
  have := Finset.sum_subtype (F := LayeredNetwork.instFintypePath N)
    (Finset.univ.filter fun q : FlowDec.Q J N.V (M.S t) (M.Act t) =>
      q.1 0 = N.root ∧ ∀ j : Fin J, N.succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ))
    (fun q => by simp) g
  refine Eq.trans this.symm ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rfl
  · by_contra hne
    exact h ⟨N.root_unique _, hg q (Ne.symm hne)⟩

theorem ec2 (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t)
    (x : M.FlowVar) (y : M.ArcVar N) (hxy : M.FNRFeasible N x y) (t : ℕ) (ht : t < T) :
    ∃ α : (N t).Path → ℝ, (∀ p, 0 ≤ α p ∧ α p ≤ 1) ∧ ∑ p, α p = 1 ∧
      ∀ (j : Fin J) (v : (N t).V j.castSucc) (s : M.S t j) (a : M.Act t j)
        (v' : (N t).V j.succ), (N t).succ j v s a = some v' →
        y t j v s a =
          ∑ p : (N t).Path,
            α p * (if p.node j.castSucc = v ∧ p.st j = s ∧ p.act j = a then 1 else 0) := by
  have hfeasA : ∀ j v s a, ((N t).succ j v s a).isSome → a ∈ M.A t j s := by
    intro j v s a h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    exact (N t).succ_feasible j v s a w hw
  obtain ⟨α, hα0, hαv, hαm, hαy⟩ := FlowDec.decomp J (N t).V (M.S t) (M.Act t) (N t).succ
    (fun j v s a => y t j v s a) (fun _ => 1)
    (fun j v s a w h => hxy.2.2.2 t ht j v s a ((N t).succ_feasible j v s a w h))
    (fun _ => zero_le_one)
    (by
      intro h
      show ∀ v : (N t).V (Fin.castSucc ⟨0, h⟩), (1:ℝ) = ∑ s, ∑ a,
        if ((N t).succ ⟨0, h⟩ v s a).isSome then y t ⟨0, h⟩ v s a else 0
      intro v
      rw [← flow_mass M x hxy.1 t ht ⟨0, h⟩]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← sum_A_univ M t ⟨0, h⟩ s]
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [hxy.2.1 t ht ⟨0, h⟩ s a ha]
        have hv : ∀ v' : (N t).V (Fin.castSucc ⟨0, h⟩), v' = v := fun v' =>
          ((N t).root_unique v').trans ((N t).root_unique v).symm
        rw [LayeredNetwork.outNodes, Finset.sum_filter,
          Fintype.sum_eq_single v (fun b hb => absurd (hv b) hb)]
      · intro a ha
        by_contra hA
        exact ha (by rw [if_neg (fun h' => hA (hfeasA _ _ _ _ h'))]))
    (by
      intro j hj w
      have := hxy.2.2.1 t ht j hj w
      rw [Finset.sum_congr rfl fun s _ => (sum_A_univ M t _ s _ (fun a ha => by
        by_contra hA; exact ha (by rw [if_neg (fun h' => hA (hfeasA _ _ _ _ h'))])))] at this
      rw [this]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => ?_
      refine sum_A_univ M t _ s _ (fun a ha => ?_)
      by_contra hA
      exact ha (by rw [if_neg (fun h' => hA (hfeasA _ _ _ _ (by rw [h']; rfl)))]))
  have hval : ∀ q : FlowDec.Q J (N t).V (M.S t) (M.Act t), α q ≠ 0 →
      ∀ j, (N t).succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ) := hαv
  have hsum : ∑ p : (N t).Path, α p.1 = 1 := by
    rw [path_sum (N t) α hval, ← hαm (N t).root]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [if_pos ((N t).root_unique _)]
  refine ⟨fun p => α p.1, fun p => ⟨hα0 _, ?_⟩, hsum, ?_⟩
  · rw [← hsum]
    exact Finset.single_le_sum (f := fun p : (N t).Path => α p.1) (fun p _ => hα0 _)
      (Finset.mem_univ p)
  · intro j v s a v' hv'
    rw [hαy j v s a v' hv']
    rw [← path_sum (N t)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      exact ite_aux _ _ _ Iff.rfl
    · intro q hq
      apply hval q
      intro h; apply hq; simp [h]

end ECAux


namespace FNRAux
open SelfAdaptingFNR
variable {J K T : ℕ}

theorem fnr_dlag (M : WDP J K T)
    (N : (t : ℕ) → LayeredNetwork M t) (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x : M.FlowVar) (y : M.ArcVar N) (hxy : M.FNRFeasible N x y) :
    M.DLAGFeasible x := by
  refine ⟨hxy.1, fun t ht k => ?_⟩
  obtain ⟨α, hα, hsum, hy⟩ := ECAux.ec2 M N x y hxy t ht
  have hpath : ∀ (p : (N t).Path) (j : Fin J),
      (N t).succ j (p.node j.castSucc) (p.st j) (p.act j) = some (p.node j.succ) :=
    fun p j => p.2.2 j
  have hx : ∀ j s a, a ∈ M.A t j s →
      x t j s a = ∑ p : (N t).Path, α p * (if p.st j = s ∧ p.act j = a then 1 else 0) := by
    intro j s a ha
    rw [hxy.2.1 t ht j s a ha, LayeredNetwork.outNodes, Finset.sum_filter]
    have h1 : ∀ v, (if ((N t).succ j v s a).isSome then y t j v s a else 0) =
        ∑ p : (N t).Path, α p *
          (if p.node j.castSucc = v ∧ p.st j = s ∧ p.act j = a then 1 else 0) := by
      intro v
      split_ifs with hs
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
        exact hy j v s a w hw
      · symm
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2, h3⟩
        apply hs
        rw [← h1, ← h2, ← h3, hpath p j]; rfl
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_eq_single (p.node j.castSucc)]
    · by_cases hc : p.st j = s ∧ p.act j = a
      · rw [if_pos ⟨rfl, hc⟩, if_pos hc]
      · rw [if_neg (fun h => hc h.2), if_neg hc]
    · intro v hv
      rw [if_neg (fun h => hv h.1.symm), mul_zero]
  have hj : ∀ j, ∑ s : M.S t j, ∑ a ∈ M.A t j s, x t j s a * M.C t k j s a =
      ∑ p : (N t).Path, α p * M.C t k j (p.st j) (p.act j) := by
    intro j
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a ha => by rw [hx j s a ha]]
    simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_eq_single (p.st j)]
    · have hmem : p.act j ∈ M.A t j (p.st j) :=
        (N t).succ_feasible j _ _ _ _ (hpath p j)
      rw [Finset.sum_eq_single_of_mem (p.act j) hmem]
      · rw [if_pos ⟨rfl, rfl⟩, mul_one]
      · intro b _ hb
        rw [if_neg (fun h => hb h.2.symm), mul_zero, zero_mul]
    · intro s hs
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (fun h => hs h.1.symm), mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
  have hfeas : ∀ p : (N t).Path, ∑ j, M.C t k j (p.st j) (p.act j) ≤ M.b k := by
    intro p
    have : p.labels ∈ M.feasiblePairs t := by
      rw [← (hN t ht).2]; exact ⟨p, rfl⟩
    exact this.2 k
  calc ∑ p : (N t).Path, ∑ j, α p * M.C t k j (p.st j) (p.act j)
      = ∑ p : (N t).Path, α p * ∑ j, M.C t k j (p.st j) (p.act j) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ p : (N t).Path, α p * M.b k :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hfeas p) (hα p).1
    _ = M.b k := by rw [← Finset.sum_mul, hsum, one_mul]

end FNRAux



open SelfAdaptingFNR

namespace DLPAux
variable {J K T : ℕ}

lemma V_lt (M : WDP J K T) {t : ℕ} (ht : t < T) (s : (j : Fin J) → M.S t j) :
    M.V t s = (M.actionSet t s).sup' (M.actionSet_nonempty ht s) fun a =>
      M.reward t s a + ∑ s' : (j : Fin J) → M.S (t + 1) j, M.transProb t s a s' * M.V (t + 1) s' := by
  rw [WDP.V]; simp [ht]

lemma V_ge (M : WDP J K T) {t : ℕ} (ht : t < T) (s : (j : Fin J) → M.S t j) (a)
    (ha : a ∈ M.actionSet t s) :
    M.reward t s a + ∑ s' : (j : Fin J) → M.S (t + 1) j, M.transProb t s a s' * M.V (t + 1) s'
      ≤ M.V t s := by
  rw [V_lt M ht]
  exact Finset.le_sup' (fun a => M.reward t s a +
    ∑ s' : (j : Fin J) → M.S (t + 1) j, M.transProb t s a s' * M.V (t + 1) s') ha

lemma V_ge_T (M : WDP J K T) {t : ℕ} (ht : ¬ t < T) (s : (j : Fin J) → M.S t j) :
    M.V t s = 0 := by
  rw [WDP.V]; simp [ht]

lemma transProb_nonneg (M : WDP J K T) (t : ℕ) (s : (j : Fin J) → M.S t j) (a)
    (ha : a ∈ M.actionSet t s) (s') : 0 ≤ M.transProb t s a s' := by
  have : ∀ j, a j ∈ M.A t j (s j) := ((M.mem_actionSet t s a).1 ha).1
  exact Finset.prod_nonneg fun j _ => M.P_nonneg t j _ _ _ (this j)

noncomputable def term (M : WDP J K T) (x : M.DLPVar) (t : ℕ) : ℝ :=
  ∑ s : (j : Fin J) → M.S t j, ∑ a ∈ M.actionSet t s, M.reward t s a * x t s a

noncomputable def mass (M : WDP J K T) (x : M.DLPVar) (t : ℕ) (s : (j : Fin J) → M.S t j) : ℝ :=
  ∑ a ∈ M.actionSet t s, x t s a

lemma s0_unique (M : WDP J K T) (s : (j : Fin J) → M.S 0 j) : s = M.s0 :=
  funext fun j => M.S0_singleton j (s j)

lemma sum_S0 (M : WDP J K T) (f : ((j : Fin J) → M.S 0 j) → ℝ) :
    ∑ s, f s = f M.s0 :=
  Fintype.sum_eq_single M.s0 fun s hs => absurd (s0_unique M s) hs

lemma weak (M : WDP J K T) (x : M.DLPVar) (hx : M.DLPFeasible x) :
    ∀ d k, k + d = T →
      ∑ t ∈ Finset.Ico k T, term M x t ≤ ∑ s, mass M x k s * M.V k s := by
  intro d
  induction d with
  | zero =>
    intro k hk
    simp only [add_zero] at hk; subst hk
    simp [V_ge_T M (lt_irrefl k)]
  | succ d ih =>
    intro k hk
    have hkT : k < T := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hkT]
    have h1 := ih (k + 1) (by omega)
    have key : ∑ s', mass M x (k + 1) s' * M.V (k + 1) s' =
        ∑ s, ∑ a ∈ M.actionSet k s, x k s a *
          ∑ s' : (j : Fin J) → M.S (k + 1) j, M.transProb k s a s' * M.V (k + 1) s' := by
      by_cases hk1 : k + 1 < T
      · simp only [mass]
        rw [Finset.sum_congr rfl fun s' _ => by rw [hx.2.1 k hk1 s']]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring
      · simp [V_ge_T M hk1]
    have h2 : term M x k + ∑ s', mass M x (k + 1) s' * M.V (k + 1) s' ≤
        ∑ s, mass M x k s * M.V k s := by
      rw [key, term, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [mass, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have := V_ge M hkT s a ha
      have hx0 := hx.2.2 k hkT s a ha
      nlinarith
    linarith

noncomputable def fval (M : WDP J K T) (t : ℕ) (s : (j : Fin J) → M.S t j)
    (a : (j : Fin J) → M.Act t j) : ℝ :=
  M.reward t s a + ∑ s' : (j : Fin J) → M.S (t + 1) j, M.transProb t s a s' * M.V (t + 1) s'

noncomputable def pol (M : WDP J K T) (t : ℕ) (ht : t < T) (s : (j : Fin J) → M.S t j) :
    (j : Fin J) → M.Act t j :=
  Classical.choose (Finset.exists_max_image (M.actionSet t s) (fval M t s)
    (M.actionSet_nonempty ht s))

lemma pol_spec (M : WDP J K T) (t : ℕ) (ht : t < T) (s : (j : Fin J) → M.S t j) :
    pol M t ht s ∈ M.actionSet t s ∧ ∀ a ∈ M.actionSet t s, fval M t s a ≤ fval M t s (pol M t ht s) :=
  Classical.choose_spec (Finset.exists_max_image (M.actionSet t s) (fval M t s)
    (M.actionSet_nonempty ht s))

lemma V_pol (M : WDP J K T) (t : ℕ) (ht : t < T) (s : (j : Fin J) → M.S t j) :
    M.V t s = fval M t s (pol M t ht s) := by
  rw [V_lt M ht]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a ha => (pol_spec M t ht s).2 a ha
  · exact Finset.le_sup' (fval M t s) (pol_spec M t ht s).1

noncomputable def w (M : WDP J K T) (t : ℕ) (s : (j : Fin J) → M.S t j)
    (a : (j : Fin J) → M.Act t j) : ℝ :=
  if ht : t < T then (if a = pol M t ht s then 1 else 0) else 0

lemma w_nonneg (M : WDP J K T) t s a : 0 ≤ w M t s a := by
  unfold w; split_ifs <;> norm_num

lemma sum_w (M : WDP J K T) (t : ℕ) (ht : t < T) (s : (j : Fin J) → M.S t j)
    (g : ((j : Fin J) → M.Act t j) → ℝ) :
    ∑ a ∈ M.actionSet t s, w M t s a * g a = g (pol M t ht s) := by
  simp only [w, ht, dite_true, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ _ _]
  simp [(pol_spec M t ht s).1]

noncomputable def mu (M : WDP J K T) : (t : ℕ) → ((j : Fin J) → M.S t j) → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun s' => ∑ s, ∑ a ∈ M.actionSet t s, M.transProb t s a s' * (mu M t s * w M t s a)

lemma mu_nonneg (M : WDP J K T) : ∀ t s, 0 ≤ mu M t s
  | 0, _ => by simp [mu]
  | t + 1, s' => by
    simp only [mu]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a ha =>
      mul_nonneg (transProb_nonneg M t s a ha s') (mul_nonneg (mu_nonneg M t s) (w_nonneg M _ _ _))

noncomputable def xopt (M : WDP J K T) : M.DLPVar := fun t s a => mu M t s * w M t s a

lemma xopt_feasible (M : WDP J K T) : M.DLPFeasible (xopt M) := by
  refine ⟨fun hT => ?_, fun t ht s => ?_, fun t ht s a ha =>
    mul_nonneg (mu_nonneg M t s) (w_nonneg M t s a)⟩
  · have := sum_w M 0 hT M.s0 (fun _ => mu M 0 M.s0)
    simp only [xopt]
    rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, this]
    simp [mu]
  · have := sum_w M (t + 1) ht s (fun _ => mu M (t + 1) s)
    simp only [xopt]
    rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, this]
    rfl

lemma value (M : WDP J K T) :
    ∀ d k, k + d = T →
      ∑ t ∈ Finset.Ico k T, term M (xopt M) t = ∑ s, mu M k s * M.V k s := by
  intro d
  induction d with
  | zero =>
    intro k hk
    simp only [add_zero] at hk; subst hk
    simp [V_ge_T M (lt_irrefl k)]
  | succ d ih =>
    intro k hk
    have hkT : k < T := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hkT, ih (k + 1) (by omega)]
    have e1 : term M (xopt M) k = ∑ s, mu M k s * M.reward k s (pol M k hkT s) := by
      unfold term xopt
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← sum_w M k hkT s (fun a => mu M k s * M.reward k s a)]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : ∑ s', mu M (k + 1) s' * M.V (k + 1) s' =
        ∑ s, mu M k s * ∑ s', M.transProb k s (pol M k hkT s) s' * M.V (k + 1) s' := by
      simp only [mu, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      have := sum_w M k hkT s (fun a => ∑ s', mu M k s * (M.transProb k s a s' * M.V (k + 1) s'))
      rw [← this]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [V_pol M k hkT s, fval]; ring

end DLPAux


open DLPAux in
theorem DLPAux.dlp_main {J K T : ℕ} (M : WDP J K T) :
    M.zDLP = (M.V 0 M.s0 : EReal) ∧
      ∃ x : M.DLPVar, M.DLPFeasible x ∧ M.DLPObjective x = M.V 0 M.s0 := by
  have hobj : ∀ x : M.DLPVar, M.DLPObjective x = ∑ t ∈ Finset.Ico 0 T, term M x t := by
    intro x; rw [WDP.DLPObjective, Finset.range_eq_Ico]; rfl
  have hle : ∀ x, M.DLPFeasible x → M.DLPObjective x ≤ M.V 0 M.s0 := by
    intro x hx
    rw [hobj]
    refine (weak M x hx T 0 (by simp)).trans (le_of_eq ?_)
    rw [sum_S0 M (fun s => mass M x 0 s * M.V 0 s)]
    by_cases hT : 0 < T
    · rw [mass, hx.1 hT, one_mul]
    · simp [V_ge_T M hT]
  have heq : M.DLPObjective (xopt M) = M.V 0 M.s0 := by
    rw [hobj, value M T 0 (by simp), sum_S0 M (fun s => mu M 0 s * M.V 0 s)]
    simp [mu]
  refine ⟨?_, xopt M, xopt_feasible M, heq⟩
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hle x hx)
  · rw [← heq]
    exact le_sSup ⟨xopt M, xopt_feasible M, rfl⟩



lemma marg {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
    (f : ∀ i, X i → ℝ) (hf : ∀ i, ∑ x, f i x = 1) (j : ι) (s : X j) :
    ∑ S : (∀ i, X i), (if S j = s then 1 else 0) * ∏ i, f i (S i) = f j s := by
  let g : ∀ i, X i → ℝ := fun i x =>
    f i x * (if h : i = j then (if cast (congrArg X h) x = s then 1 else 0) else 1)
  have h1 : ∀ S : (∀ i, X i), (if S j = s then 1 else 0) * ∏ i, f i (S i) = ∏ i, g i (S i) := by
    intro S
    simp only [g, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl fun S _ => h1 S, ← Fintype.prod_sum]
  rw [Finset.prod_eq_single j]
  · simp only [g, dif_pos rfl, cast_eq]
    simp
  · intro b _ hb
    simp only [g, dif_neg hb, mul_one, hf b]
  · simp

lemma swap22 {α β γ δ : Type} (s1 : Finset α) (t1 : α → Finset β) (s2 : Finset γ)
    (t2 : γ → Finset δ) (f : α → β → γ → δ → ℝ) :
    ∑ a ∈ s1, ∑ b ∈ t1 a, ∑ c ∈ s2, ∑ d ∈ t2 c, f a b c d =
      ∑ c ∈ s2, ∑ d ∈ t2 c, ∑ a ∈ s1, ∑ b ∈ t1 a, f a b c d := by
  calc ∑ a ∈ s1, ∑ b ∈ t1 a, ∑ c ∈ s2, ∑ d ∈ t2 c, f a b c d
      = ∑ x ∈ s1.sigma t1, ∑ c ∈ s2, ∑ d ∈ t2 c, f x.1 x.2 c d := Finset.sum_sigma' _ _ _
    _ = ∑ x ∈ s1.sigma t1, ∑ y ∈ s2.sigma t2, f x.1 x.2 y.1 y.2 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_sigma' _ _ _
    _ = ∑ y ∈ s2.sigma t2, ∑ x ∈ s1.sigma t1, f x.1 x.2 y.1 y.2 := Finset.sum_comm
    _ = ∑ y ∈ s2.sigma t2, ∑ a ∈ s1, ∑ b ∈ t1 a, f a b y.1 y.2 :=
        Finset.sum_congr rfl fun y _ => (Finset.sum_sigma' s1 t1 (fun a b => f a b y.1 y.2)).symm
    _ = _ := (Finset.sum_sigma' s2 t2 (fun c d => ∑ a ∈ s1, ∑ b ∈ t1 a, f a b c d)).symm

namespace D2F
open SelfAdaptingFNR
variable {J K T : ℕ}

noncomputable def xm (M : WDP J K T) (x'' : M.DLPVar) : M.FlowVar := fun t j s a =>
  ∑ S : (j : Fin J) → M.S t j, ∑ A ∈ M.actionSet t S,
    x'' t S A * (if S j = s ∧ A j = a then 1 else 0)

noncomputable def ym (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t) (x'' : M.DLPVar) :
    M.ArcVar N := fun t j v s a =>
  ∑ p : (N t).Path, x'' t p.st p.act *
    (if p.node j.castSucc = v ∧ p.st j = s ∧ p.act j = a then 1 else 0)

lemma mem_A (M : WDP J K T) {t : ℕ} {S : (j : Fin J) → M.S t j} {A : (j : Fin J) → M.Act t j}
    (h : A ∈ M.actionSet t S) (j : Fin J) : A j ∈ M.A t j (S j) :=
  ((M.mem_actionSet t S A).1 h).1 j

lemma sum_ind (M : WDP J K T) {t : ℕ} (j : Fin J) (s0 : M.S t j) (a0 : M.Act t j)
    (h : a0 ∈ M.A t j s0) (g : M.S t j → M.Act t j → ℝ) :
    ∑ s, ∑ a ∈ M.A t j s, g s a * (if s0 = s ∧ a0 = a then 1 else 0) = g s0 a0 := by
  rw [Fintype.sum_eq_single s0]
  · rw [Finset.sum_eq_single_of_mem a0 h]
    · rw [if_pos ⟨rfl, rfl⟩, mul_one]
    · intro b _ hb; rw [if_neg (fun h => hb h.2.symm), mul_zero]
  · intro s hs
    exact Finset.sum_eq_zero fun a _ => by rw [if_neg (fun h => hs h.1.symm), mul_zero]

lemma sum_ind1 (M : WDP J K T) {t : ℕ} (j : Fin J) (s0 : M.S t j) (a0 : M.Act t j)
    (h : a0 ∈ M.A t j s0) (s : M.S t j) :
    ∑ a ∈ M.A t j s, (if s0 = s ∧ a0 = a then (1:ℝ) else 0) = if s0 = s then 1 else 0 := by
  by_cases hs : s0 = s
  · subst hs
    rw [if_pos rfl, Finset.sum_eq_single_of_mem a0 h]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]
  · rw [if_neg hs]; exact Finset.sum_eq_zero fun a _ => if_neg (fun h => hs h.1)

lemma sum_indP (M : WDP J K T) {t : ℕ} (j : Fin J) (s0 : M.S t j) (a0 : M.Act t j)
    (h : a0 ∈ M.A t j s0) (P : Prop) [Decidable P] (c : ℝ) :
    ∑ s, ∑ a ∈ M.A t j s, c * (if P ∧ s0 = s ∧ a0 = a then 1 else 0) =
      c * (if P then 1 else 0) := by
  by_cases hP : P
  · have := sum_ind M j s0 a0 h (fun _ _ => c)
    rw [if_pos hP, mul_one]
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : s0 = s ∧ a0 = a
    · rw [if_pos ⟨hP, hc⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.2), if_neg hc]
  · rw [if_neg hP, mul_zero]
    exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => by
      rw [if_neg (fun h => hP h.1), mul_zero]

lemma path_sum_labels (M : WDP J K T) {t : ℕ} (N : LayeredNetwork M t)
    (hN : N.IsFeasibilityNetwork)
    (f : ((j : Fin J) → M.S t j) → ((j : Fin J) → M.Act t j) → ℝ) :
    ∑ p : N.Path, f p.st p.act = ∑ S, ∑ A ∈ M.actionSet t S, f S A := by
  have e1 : ∑ p : N.Path, f p.st p.act =
      ∑ z ∈ Finset.univ.image (fun p : N.Path => p.labels), f z.1 z.2 :=
    (Finset.sum_image (f := fun z => f z.1 z.2) (s := Finset.univ)
      (fun a _ b _ h => hN.1 h)).symm
  have e2 : Finset.univ.image (fun p : N.Path => p.labels) =
      Finset.univ.filter (fun z => z ∈ M.feasiblePairs t) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [← hN.2]; rfl
  rw [e1, e2, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext A; simp [WDP.mem_actionSet]

lemma path_arc {M : WDP J K T} {t : ℕ} {N : LayeredNetwork M t} (p : N.Path) (j : Fin J) :
    N.succ j (p.node j.castSucc) (p.st j) (p.act j) = some (p.node j.succ) := p.2.2 j

lemma path_A {M : WDP J K T} {t : ℕ} {N : LayeredNetwork M t} (p : N.Path) (j : Fin J) :
    p.act j ∈ M.A t j (p.st j) := N.succ_feasible j _ _ _ _ (path_arc p j)

lemma ite_sum {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (F : ι → ℝ) :
    (if c then ∑ i, F i else 0) = ∑ i, if c then F i else 0 := by
  split_ifs <;> simp

lemma L1 (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t) (x'' : M.DLPVar) (t : ℕ)
    (j : Fin J) (w : (N t).V j.castSucc) :
    ∑ s, ∑ a ∈ M.A t j s, (if ((N t).succ j w s a).isSome then ym M N x'' t j w s a else 0) =
      ∑ p : (N t).Path, x'' t p.st p.act * (if p.node j.castSucc = w then 1 else 0) := by
  have h1 : ∀ s a, (if ((N t).succ j w s a).isSome then ym M N x'' t j w s a else 0) =
      ym M N x'' t j w s a := by
    intro s a
    split_ifs with hs
    · rfl
    · symm
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2, h3⟩
      apply hs
      rw [← h1, ← h2, ← h3, path_arc p j]; rfl
  simp only [h1]
  simp only [ym]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact sum_indP M j (p.st j) (p.act j) (path_A p j) _ _

lemma R1 (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t) (x'' : M.DLPVar) (t : ℕ)
    (j : Fin J) (w : (N t).V j.succ) :
    ∑ v' : (N t).V j.castSucc, ∑ s', ∑ a' ∈ M.A t j s',
        (if (N t).succ j v' s' a' = some w then ym M N x'' t j v' s' a' else 0) =
      ∑ p : (N t).Path, x'' t p.st p.act * (if p.node j.succ = w then 1 else 0) := by
  simp only [ym, ite_sum]
  rw [Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun v' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single (p.node j.castSucc)]
  · rw [Fintype.sum_eq_single (p.st j)]
    · rw [Finset.sum_eq_single_of_mem (p.act j) (path_A p j)]
      · rw [path_arc p j, if_pos (show p.node j.castSucc = p.node j.castSucc ∧ p.st j = p.st j ∧
          p.act j = p.act j from ⟨rfl, rfl, rfl⟩), mul_one]
        by_cases hw : p.node j.succ = w
        · rw [if_pos (by rw [hw]), if_pos hw, mul_one]
        · rw [if_neg (fun h => hw (Option.some_injective _ h)), if_neg hw, mul_zero]
      · intro b _ hb
        rw [if_neg (show ¬ (p.node j.castSucc = p.node j.castSucc ∧ p.st j = p.st j ∧
          p.act j = b) from fun h => hb h.2.2.symm), mul_zero, ite_self]
    · intro s hs
      exact Finset.sum_eq_zero fun a _ => by
        rw [if_neg (show ¬ (p.node j.castSucc = p.node j.castSucc ∧ p.st j = s ∧
          p.act j = a) from fun h => hs h.2.1.symm), mul_zero, ite_self]
  · intro v hv
    exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => by
      rw [if_neg (show ¬ (p.node j.castSucc = v ∧ p.st j = s ∧
          p.act j = a) from fun h => hv h.1.symm), mul_zero, ite_self]

lemma hmass (M : WDP J K T) (x'' : M.DLPVar) (t : ℕ) (j : Fin J) (s : M.S t j) :
    ∑ a ∈ M.A t j s, xm M x'' t j s a =
      ∑ S : (j : Fin J) → M.S t j, (if S j = s then 1 else 0) * ∑ A ∈ M.actionSet t S, x'' t S A := by
  simp only [xm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [← Finset.mul_sum, sum_ind1 M j (S j) (A j) (mem_A M hA j) s, mul_comm]

theorem d2f (M : WDP J K T)
    (N : (t : ℕ) → LayeredNetwork M t) (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x'' : M.DLPVar) (hx'' : M.DLPFeasible x'') :
    ∃ (x : M.FlowVar) (y : M.ArcVar N), M.FNRFeasible N x y ∧
      M.flowObjective x = M.DLPObjective x'' := by
  refine ⟨xm M x'', ym M N x'', ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · -- (7)
    intro hT j
    rw [hmass]
    rw [Fintype.sum_eq_single M.s0 (fun S hS => absurd (funext fun j => M.S0_singleton j (S j)) hS)]
    rw [if_pos rfl, one_mul]
    exact hx''.1 hT
  · -- (8)
    intro t ht j s
    rw [hmass]
    simp only [hx''.2.1 t ht]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    -- LHS: ∑ S', ∑ S, ∑ A' ...
    have lhs : ∀ S' : (j : Fin J) → M.S t j,
        ∑ S : (j : Fin J) → M.S (t + 1) j, ∑ A' ∈ M.actionSet t S',
          (if S j = s then 1 else 0) * (M.transProb t S' A' S * x'' t S' A') =
        ∑ A' ∈ M.actionSet t S', x'' t S' A' * M.P t j (S' j) (A' j) s := by
      intro S'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A' hA' => ?_
      rw [← marg (fun i x => M.P t i (S' i) (A' i) x)
        (fun i => M.P_sum_one t i _ _ (mem_A M hA' i)) j s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [WDP.transProb]; ring
    simp only [lhs]
    simp only [xm, Finset.mul_sum]
    rw [swap22]
    refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun A' hA' => ?_
    rw [← sum_ind M j (S' j) (A' j) (mem_A M hA' j)
      (fun s' a' => x'' t S' A' * M.P t j s' a' s)]
    refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a' _ => by ring
  · -- (10)
    intro t ht j s a _
    exact Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun A hA =>
      mul_nonneg (hx''.2.2 t ht S A hA) (by split_ifs <;> norm_num)
  · -- (18)
    intro t ht j s a ha
    rw [LayeredNetwork.outNodes, Finset.sum_filter]
    have := L1 M N x'' t j
    have h2 : ∑ v, (if ((N t).succ j v s a).isSome then ym M N x'' t j v s a else 0) =
        ∑ p : (N t).Path, x'' t p.st p.act * (if p.st j = s ∧ p.act j = a then 1 else 0) := by
      have h1 : ∀ v, (if ((N t).succ j v s a).isSome then ym M N x'' t j v s a else 0) =
          ym M N x'' t j v s a := by
        intro v
        split_ifs with hs
        · rfl
        · symm
          refine Finset.sum_eq_zero fun p _ => ?_
          rw [if_neg, mul_zero]
          rintro ⟨h1, h2, h3⟩
          apply hs
          rw [← h1, ← h2, ← h3, path_arc p j]; rfl
      simp only [h1]
      simp only [ym]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_eq_single (p.node j.castSucc)]
      · by_cases hc : p.st j = s ∧ p.act j = a
        · rw [if_pos ⟨rfl, hc⟩, if_pos hc]
        · rw [if_neg (fun h => hc h.2), if_neg hc]
      · intro v hv
        rw [if_neg (fun h => hv h.1.symm), mul_zero]
    rw [h2, path_sum_labels M (N t) (hN t ht)
      (fun S A => x'' t S A * (if S j = s ∧ A j = a then 1 else 0))]
    rfl
  · -- (19)
    intro t ht j hj w
    exact (L1 M N x'' t ⟨j + 1, hj⟩ w).trans (R1 M N x'' t j w).symm
  · -- (20)
    intro t ht j v s a _
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (by split_ifs <;> norm_num)
    have : p.labels ∈ M.feasiblePairs t := by rw [← (hN t ht).2]; exact ⟨p, rfl⟩
    exact hx''.2.2 t ht _ _ ((M.mem_actionSet t _ _).2 this)
  · -- objective
    unfold WDP.flowObjective WDP.DLPObjective
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [xm, Finset.mul_sum]
    have : ∀ S : (j : Fin J) → M.S t j, ∀ A ∈ M.actionSet t S,
        ∑ j, ∑ s, ∑ a ∈ M.A t j s, M.r t j s a * (x'' t S A * (if S j = s ∧ A j = a then 1 else 0)) =
        M.reward t S A * x'' t S A := by
      intro S A hA
      rw [WDP.reward, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sum_ind M j (S j) (A j) (mem_A M hA j) (fun s a => M.r t j s a * x'' t S A)]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
    rw [show (∑ S, ∑ A ∈ M.actionSet t S, M.reward t S A * x'' t S A) =
      ∑ S, ∑ A ∈ M.actionSet t S, ∑ j, ∑ s, ∑ a ∈ M.A t j s,
        M.r t j s a * (x'' t S A * (if S j = s ∧ A j = a then 1 else 0)) from
      Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun A hA => (this S A hA).symm]
    rw [Finset.sum_congr rfl fun j _ => swap22 Finset.univ (fun s => M.A t j s) Finset.univ
      (fun S => M.actionSet t S)
      (fun s a S A => M.r t j s a * (x'' t S A * (if S j = s ∧ A j = a then 1 else 0)))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_comm

end D2F



open SelfAdaptingFNR in
theorem solution {J K T : ℕ} (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t)
    (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork) :
    M.zFNR N ≤ M.zLAG ∧ (M.V 0 M.s0 : EReal) ≤ M.zFNR N := by
  constructor
  · apply sSup_le
    rintro _ ⟨xy, hxy, rfl⟩
    exact le_sSup ⟨xy.1, FNRAux.fnr_dlag M N hN xy.1 xy.2 hxy, rfl⟩
  · obtain ⟨x'', hx'', hobj⟩ := (DLPAux.dlp_main M).2
    obtain ⟨x, y, hxy, hval⟩ := D2F.d2f M N hN x'' hx'' 
    rw [← hobj, ← hval]
    exact le_sSup ⟨(x, y), hxy, rfl⟩
