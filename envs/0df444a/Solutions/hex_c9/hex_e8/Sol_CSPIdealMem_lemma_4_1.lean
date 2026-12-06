-- Prove2me | solution 1 for CSPIdealMem.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:31:50.609302+00:00
-- url     : https://prove2.me/submissions/0b25d141-9192-4cc7-9d6b-691ab833f24e

import Mathlib
import Definitions.hex_0c.hex_f2.Def_CSPIdealMem_RowsAP

set_option autoImplicit false

namespace CSP41
open Finset CSPIdealMem

open Classical

variable {A B : Type} [Fintype A] [Fintype B]

lemma adj_ll (E : Set (A × B)) (a a' : A) : ¬ (edgeGraph E).Adj (Sum.inl a) (Sum.inl a') := by
  simp [edgeGraph, SimpleGraph.fromRel_adj]

lemma adj_rr (E : Set (A × B)) (b b' : B) : ¬ (edgeGraph E).Adj (Sum.inr b) (Sum.inr b') := by
  simp [edgeGraph, SimpleGraph.fromRel_adj]

lemma adj_lr (E : Set (A × B)) (a : A) (b : B) :
    (edgeGraph E).Adj (Sum.inl a) (Sum.inr b) ↔ (a, b) ∈ E := by
  simp [edgeGraph, SimpleGraph.fromRel_adj]

lemma adj_rl (E : Set (A × B)) (a : A) (b : B) :
    (edgeGraph E).Adj (Sum.inr b) (Sum.inl a) ↔ (a, b) ∈ E := by
  simp [edgeGraph, SimpleGraph.fromRel_adj]

/-- the conditions of Lemma 4.1 -/
def Good (E : Set (A × B)) (x : (A → ℚ) × (B → ℚ)) : Prop :=
  ((∀ a : A, (∀ w, ¬ (edgeGraph E).Adj (Sum.inl a) w) → x.1 a = 0) ∧
    (∀ b : B, (∀ w, ¬ (edgeGraph E).Adj (Sum.inr b) w) → x.2 b = 0)) ∧
  ∀ K : (edgeGraph E).ConnectedComponent,
    (∃ x y, (edgeGraph E).Adj x y ∧ (edgeGraph E).connectedComponentMk x = K) →
    ∑ a ∈ Finset.univ.filter (fun a => (edgeGraph E).connectedComponentMk (Sum.inl a) = K), x.1 a =
      ∑ b ∈ Finset.univ.filter (fun b => (edgeGraph E).connectedComponentMk (Sum.inr b) = K), x.2 b

lemma good_of_mem (E : Set (A × B)) (x : (A → ℚ) × (B → ℚ)) (hx : x ∈ edgeSpan E) :
    Good E x := by
  classical
  unfold edgeSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hy
    have hA : (edgeGraph E).Adj (Sum.inl a) (Sum.inr b) := (adj_lr E a b).2 hab
    refine ⟨⟨fun a' ha' => ?_, fun b' hb' => ?_⟩, fun K _ => ?_⟩
    · have : a' ≠ a := by rintro rfl; exact ha' _ hA
      simp [Pi.single_apply, this]
    · have : b' ≠ b := by rintro rfl; exact hb' _ hA.symm
      simp [Pi.single_apply, this]
    · simp only
      rw [sum_pi_single', sum_pi_single']
      simp only [mem_filter, mem_univ, true_and]
      rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hA]
  | zero => simp [Good]
  | add y z _ _ hy hz =>
    refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, fun K hK => ?_⟩
    · show y.1 a + z.1 a = 0
      rw [hy.1.1 a ha, hz.1.1 a ha, add_zero]
    · show y.2 b + z.2 b = 0
      rw [hy.1.2 b hb, hz.1.2 b hb, add_zero]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib, hy.2 K hK, hz.2 K hK]
  | smul r y _ hy =>
    refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, fun K hK => ?_⟩
    · show r * y.1 a = 0
      rw [hy.1.1 a ha, mul_zero]
    · show r * y.2 b = 0
      rw [hy.1.2 b hb, mul_zero]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sum, hy.2 K hK]

lemma mem_of_good (E : Set (A × B)) (x : (A → ℚ) × (B → ℚ)) (hx : Good E x) :
    x ∈ edgeSpan E := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hf0 : ∀ y ∈ edgeSpan E, f y = 0 := fun y hy => by
    have h1 : f y ∈ (edgeSpan E).map f := Submodule.mem_map_of_mem hy
    rw [hmap, Submodule.mem_bot] at h1
    exact h1
  set G := edgeGraph E
  let α : A → ℚ := fun a => f (Pi.single a 1, 0)
  let β : B → ℚ := fun b => f (0, Pi.single b 1)
  have hedge : ∀ a b, (a, b) ∈ E → α a + β b = 0 := by
    intro a b hab
    have : f (Pi.single a 1, Pi.single b 1) = 0 :=
      hf0 _ (Submodule.subset_span ⟨(a, b), hab, rfl⟩)
    rw [← this, ← map_add]; simp
  have hdec : ∀ y : (A → ℚ) × (B → ℚ),
      f y = ∑ a, y.1 a * α a + ∑ b, y.2 b * β b := by
    intro y
    have hy : y = ∑ a, y.1 a • ((Pi.single a 1 : A → ℚ), (0 : B → ℚ)) +
        ∑ b, y.2 b • ((0 : A → ℚ), (Pi.single b 1 : B → ℚ)) := by
      ext i <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
        Prod.smul_snd, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true, Pi.zero_apply,
        sum_const_zero, add_zero, zero_add, smul_zero]
    conv_lhs => rw [hy]
    rw [map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, α, β]
  let c : A ⊕ B → ℚ := Sum.elim α (fun b => - β b)
  have hcadj : ∀ v w, G.Adj v w → c v = c w := by
    intro v w h
    rcases v with a | b <;> rcases w with a' | b'
    · exact absurd h (adj_ll E a a')
    · have := hedge a b' ((adj_lr E a b').1 h); simp [c]; linarith
    · have := hedge a' b ((adj_rl E a' b).1 h); simp [c]; linarith
    · exact absurd h (adj_rr E b b')
  have hcreach : ∀ v w, G.Reachable v w → c v = c w := by
    intro v w ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hcadj _ _ h).trans ih
  let cK : G.ConnectedComponent → ℚ := fun K => c (Quot.out K)
  have hcK : ∀ v, c v = cK (G.connectedComponentMk v) := by
    intro v
    apply hcreach
    exact SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v)).symm
  have hval : f x = 0 := by
    rw [hdec]
    have h1 : ∑ a, x.1 a * α a = ∑ a, cK (G.connectedComponentMk (Sum.inl a)) * x.1 a := by
      refine sum_congr rfl fun a _ => ?_
      rw [← hcK]; simp [c, mul_comm]
    have h2 : ∑ b, x.2 b * β b = - ∑ b, cK (G.connectedComponentMk (Sum.inr b)) * x.2 b := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← hcK]; simp [c, mul_comm]
    rw [h1, h2]
    set T := (univ : Finset (A ⊕ B)).image G.connectedComponentMk
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := T) (g := fun a => G.connectedComponentMk (Sum.inl a))
        (fun a _ => mem_image_of_mem _ (mem_univ _)),
      ← sum_fiberwise_of_maps_to (s := univ) (t := T) (g := fun b => G.connectedComponentMk (Sum.inr b))
        (fun b _ => mem_image_of_mem _ (mem_univ _)), ← sub_eq_add_neg, ← sum_sub_distrib]
    refine sum_eq_zero fun K _ => ?_
    have e1 : ∑ a ∈ univ.filter (fun a => G.connectedComponentMk (Sum.inl a) = K),
        cK (G.connectedComponentMk (Sum.inl a)) * x.1 a =
        cK K * ∑ a ∈ univ.filter (fun a => G.connectedComponentMk (Sum.inl a) = K), x.1 a := by
      rw [mul_sum]; refine sum_congr rfl fun a ha => ?_
      rw [(mem_filter.1 ha).2]
    have e2 : ∑ b ∈ univ.filter (fun b => G.connectedComponentMk (Sum.inr b) = K),
        cK (G.connectedComponentMk (Sum.inr b)) * x.2 b =
        cK K * ∑ b ∈ univ.filter (fun b => G.connectedComponentMk (Sum.inr b) = K), x.2 b := by
      rw [mul_sum]; refine sum_congr rfl fun b hb => ?_
      rw [(mem_filter.1 hb).2]
    rw [e1, e2, ← mul_sub]
    by_cases hK : ∃ v w, G.Adj v w ∧ G.connectedComponentMk v = K
    · rw [hx.2 K hK, sub_self, mul_zero]
    · have hiso : ∀ v, G.connectedComponentMk v = K → ∀ w, ¬ G.Adj v w :=
        fun v hv w h => hK ⟨v, w, h, hv⟩
      rw [sum_eq_zero fun a ha => hx.1.1 a (hiso _ (mem_filter.1 ha).2),
        sum_eq_zero fun b hb => hx.1.2 b (hiso _ (mem_filter.1 hb).2), sub_self, mul_zero]
  exact hf hval

theorem main (E : Set (A × B)) (u : A → ℚ) (v : B → ℚ) :
    (u, v) ∈ edgeSpan E ↔ Good E (u, v) :=
  ⟨good_of_mem E _, mem_of_good E _⟩

end CSP41

open Classical in
theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Set (A × B)) (u : A → ℚ) (v : B → ℚ) :
    (u, v) ∈ CSPIdealMem.edgeSpan E ↔
      ((∀ a : A, (∀ w, ¬ (CSPIdealMem.edgeGraph E).Adj (Sum.inl a) w) → u a = 0) ∧
        (∀ b : B, (∀ w, ¬ (CSPIdealMem.edgeGraph E).Adj (Sum.inr b) w) → v b = 0)) ∧
      ∀ K : (CSPIdealMem.edgeGraph E).ConnectedComponent,
        (∃ x y, (CSPIdealMem.edgeGraph E).Adj x y ∧
          (CSPIdealMem.edgeGraph E).connectedComponentMk x = K) →
        ∑ a ∈ Finset.univ.filter
            (fun a => (CSPIdealMem.edgeGraph E).connectedComponentMk (Sum.inl a) = K), u a =
          ∑ b ∈ Finset.univ.filter
            (fun b => (CSPIdealMem.edgeGraph E).connectedComponentMk (Sum.inr b) = K), v b :=
  CSP41.main E u v

#print axioms solution
