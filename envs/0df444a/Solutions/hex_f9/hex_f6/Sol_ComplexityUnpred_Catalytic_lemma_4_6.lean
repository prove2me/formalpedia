-- Prove2me | solution 1 for ComplexityUnpred.Catalytic.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:28:08.114782+00:00
-- url     : https://prove2.me/submissions/7ddc9b96-4150-4ace-a2a6-8ed8e16cebd6

import Mathlib
import Definitions.hex_0c.hex_e2.Def_ComplexityUnpred_Catalytic_WeakExcess

section
namespace ComplexityUnpred.Catalytic.Dev.L46
open Classical

variable {n ℓ : ℕ}

lemma insertAt_eraseAt (s : Fin n → Bool) (i : Fin n) : insertAt (eraseAt s i) i (s i) = s := by
  funext j
  unfold insertAt eraseAt
  by_cases h : j.val < i.val
  · simp [h]
  · by_cases h' : j.val = i.val
    · have : j = i := Fin.ext h'
      subst this
      simp
    · have h2 : ¬ (j.val - 1 < i.val) := by omega
      simp only [h, h', dite_false, h2, if_false]
      congr 1
      ext
      simp
      omega

lemma insertAt_eraseAt_flip (s : Fin n → Bool) (i : Fin n) :
    insertAt (eraseAt s i) i (!s i) = flipAt s i := by
  funext j
  unfold insertAt eraseAt flipAt
  by_cases h : j.val < i.val
  · have : j ≠ i := fun e => by subst e; omega
    simp [h, Function.update_of_ne this]
  · by_cases h' : j.val = i.val
    · have : j = i := Fin.ext h'
      subst this
      simp
    · have : j ≠ i := fun e => h' (by rw [e])
      have h2 : ¬ (j.val - 1 < i.val) := by omega
      simp only [h, h', dite_false, h2, if_false, Function.update_of_ne this]
      congr 1
      ext
      simp
      omega


lemma cp_split {α : Type} (E : Multiset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    E.countP p = E.countP (fun e => p e ∧ q e) + E.countP (fun e => p e ∧ ¬ q e) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    simp only [Multiset.countP_cons, ih]
    by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] <;> omega

lemma flip_ne (t : Fin n → Bool) (i : Fin n) : flipAt t i ≠ t := by
  intro h
  have := congrFun h i
  simp [flipAt] at this

lemma flip_flip (t : Fin n → Bool) (i : Fin n) : flipAt (flipAt t i) i = t := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

lemma eq_or_flip {t h : Fin n → Bool} {i : Fin n} (H : ∀ j, t j ≠ h j → j = i) :
    h = t ∨ h = flipAt t i := by
  by_cases e : h = t
  · exact Or.inl e
  · right
    funext j
    by_cases hj : j = i
    · subst hj
      have : t j ≠ h j := by
        intro c; apply e; funext k
        by_contra hk
        have := H k (fun c' => hk c'.symm)
        subst this
        exact hk c.symm
      simp [flipAt]
      cases ht : t j <;> cases hh : h j <;> simp_all
    · have := fun c => hj (H j c)
      simp only [flipAt, Function.update_of_ne hj]
      by_contra hc
      exact this (fun c => hc c.symm)


lemma cross_count (G : HypercubeDigraph n ℓ) (hG : G.IsDeterministic) (v : Fin n → Bool)
    (l : Fin ℓ → Bool) :
    G.E.countP (fun e => e.1 = v ∧ e.2.1 ≠ v ∧ e.2.2 = l) = if G.EdgeExists v l then 1 else 0 := by
  have hle : G.E.countP (fun e => e.1 = v ∧ e.2.1 ≠ v ∧ e.2.2 = l) ≤ 1 := by
    calc G.E.countP (fun e => e.1 = v ∧ e.2.1 ≠ v ∧ e.2.2 = l)
        ≤ G.E.countP (fun e => e.1 = v ∧ e.2.2 = l) :=
          by
            rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
            exact Multiset.card_le_card (Multiset.monotone_filter_right _ (fun x hx => ⟨hx.1, hx.2.2⟩))
      _ = (G.E.filter (fun e => e.1 = v ∧ e.2.2 = l)).card := Multiset.countP_eq_card_filter _ _
      _ ≤ 1 := hG.1 v l
  by_cases hE : G.EdgeExists v l
  · rw [if_pos hE]
    obtain ⟨e, he, h1, h2, h3⟩ := hE
    have : 0 < G.E.countP (fun e => e.1 = v ∧ e.2.1 ≠ v ∧ e.2.2 = l) :=
      Multiset.countP_pos.mpr ⟨e, he, h1, h3, h2⟩
    omega
  · rw [if_neg hE]
    rw [Multiset.countP_eq_zero]
    intro e he ⟨h1, h2, h3⟩
    exact hE ⟨e, he, h1, h3, h2⟩

lemma diff_count (G : HypercubeDigraph n ℓ) (hG : G.IsDeterministic) (s : Fin n → Bool)
    (l : Fin ℓ → Bool) :
    (G.E.countP (fun e => e.2.1 = s ∧ e.2.2 = l) : ℤ) - G.E.countP (fun e => e.1 = s ∧ e.2.2 = l)
      = (if G.EdgeExists (flipAt s (G.ind l)) l then 1 else 0) - (if G.EdgeExists s l then 1 else 0) := by
  set i := G.ind l with hi
  have loc : ∀ e ∈ G.E, e.2.2 = l → e.2.1 = e.1 ∨ e.2.1 = flipAt e.1 i := by
    intro e he hl
    apply eq_or_flip
    intro j hj
    have := hG.2 e he j hj
    rw [hl] at this
    exact this
  have a1 := cp_split G.E (fun e => e.2.1 = s ∧ e.2.2 = l) (fun e => e.1 = s)
  have c1 := cp_split G.E (fun e => e.1 = s ∧ e.2.2 = l) (fun e => e.2.1 = s)
  have eqloop : G.E.countP (fun e => (e.2.1 = s ∧ e.2.2 = l) ∧ e.1 = s)
      = G.E.countP (fun e => (e.1 = s ∧ e.2.2 = l) ∧ e.2.1 = s) :=
    Multiset.countP_congr rfl (fun x _ => by simp only [eq_iff_iff]; tauto)
  have eqA : G.E.countP (fun e => (e.2.1 = s ∧ e.2.2 = l) ∧ ¬ e.1 = s)
      = G.E.countP (fun e => e.1 = flipAt s i ∧ e.2.1 ≠ flipAt s i ∧ e.2.2 = l) := by
    apply Multiset.countP_congr rfl
    intro e he
    simp only [eq_iff_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := loc e he h2
      have h4 : e.1 = flipAt s i := by
        rcases this with c | c
        · exact absurd (c.symm.trans h1) h3
        · rw [h1] at c
          rw [c, flip_flip]
      refine ⟨h4, ?_, h2⟩
      rw [h1]; exact (flip_ne s i).symm
    · rintro ⟨h1, h2, h3⟩
      have := loc e he h3
      have h4 : e.2.1 = s := by
        rcases this with c | c
        · exact absurd (c.trans h1) h2
        · rw [c, h1, flip_flip]
      refine ⟨⟨h4, h3⟩, ?_⟩
      rw [h1]; exact flip_ne s i
  have eqB : G.E.countP (fun e => (e.1 = s ∧ e.2.2 = l) ∧ ¬ e.2.1 = s)
      = G.E.countP (fun e => e.1 = s ∧ e.2.1 ≠ s ∧ e.2.2 = l) :=
    Multiset.countP_congr rfl (fun x _ => by simp only [eq_iff_iff]; tauto)
  rw [cross_count G hG] at eqA eqB
  rw [a1, c1, eqloop, eqA, eqB]
  push_cast
  ring


lemma sum_lab {α : Type} {ℓ : ℕ} (E : Multiset (α × α × (Fin ℓ → Bool))) (p : (α × α × (Fin ℓ → Bool)) → Prop)
    [DecidablePred p] :
    E.countP p = ∑ l : Fin ℓ → Bool, E.countP (fun e => p e ∧ e.2.2 = l) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    simp only [Multiset.countP_cons, Finset.sum_add_distrib, ih]
    congr 1
    by_cases hp : p a
    · simp [hp]
    · simp [hp]

lemma pred_sum (x : Bool) (A B : Prop) [Decidable A] [Decidable B] (P0 : Bool → Bool)
    (h0 : x = true → ∀ b, P0 b = (if B ∧ ¬ A then true else if A ∧ ¬ B then false else b))
    (h1 : x = false → ∀ b, P0 b = (if A ∧ ¬ B then true else if B ∧ ¬ A then false else b)) :
    (∑ b : Bool, if (P0 b == x) = true then (1 : ℝ) else 0)
      = 1 + ((if B then 1 else 0) - (if A then 1 else 0)) := by
  rw [Fintype.sum_bool]
  cases x
  · rw [h1 rfl, h1 rfl]
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  · rw [h0 rfl, h0 rfl]
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]


lemma per_label (G : HypercubeDigraph n ℓ) (s : Fin n → Bool) (l : Fin ℓ → Bool) :
    (∑ b : Bool, if ((G.predictor l b).succeeds s) = true then (1 : ℝ) else 0)
      = 1 + ((if G.EdgeExists (flipAt s (G.ind l)) l then 1 else 0)
              - (if G.EdgeExists s l then 1 else 0)) := by
  have := pred_sum (s (G.ind l)) (G.EdgeExists s l) (G.EdgeExists (flipAt s (G.ind l)) l)
    (fun b => (G.predictor l b).P (eraseAt s (G.ind l)))
    (by
      intro hx b
      simp only [HypercubeDigraph.predictor]
      have e1 : insertAt (eraseAt s (G.ind l)) (G.ind l) true = s := by
        rw [← hx]; exact insertAt_eraseAt s _
      have e0 : insertAt (eraseAt s (G.ind l)) (G.ind l) false = flipAt s (G.ind l) := by
        rw [← insertAt_eraseAt_flip, hx]; rfl
      rw [e1, e0])
    (by
      intro hx b
      simp only [HypercubeDigraph.predictor]
      have e0 : insertAt (eraseAt s (G.ind l)) (G.ind l) false = s := by
        rw [← hx]; exact insertAt_eraseAt s _
      have e1 : insertAt (eraseAt s (G.ind l)) (G.ind l) true = flipAt s (G.ind l) := by
        rw [← insertAt_eraseAt_flip, hx]; rfl
      rw [e1, e0])
  simpa [MiddleBitPredictor.succeeds, HypercubeDigraph.predictor] using this

end ComplexityUnpred.Catalytic.Dev.L46

namespace ComplexityUnpred.Catalytic
open Classical

theorem chk_lemma_4_6 {n ℓ : ℕ} (G : HypercubeDigraph n ℓ) (hG : G.IsDeterministic)
    (s : Fin n → Bool) :
    famProb (fun p : (Fin ℓ → Bool) × Bool => (G.predictors p).succeeds) s =
      1 / 2 + ((G.inDeg s : ℝ) - (G.outDeg s : ℝ)) / 2 ^ (ℓ + 1) := by
  open Dev.L46 in
  have hin : G.inDeg s = ∑ l : Fin ℓ → Bool, G.E.countP (fun e => e.2.1 = s ∧ e.2.2 = l) :=
    sum_lab G.E (fun e => e.2.1 = s)
  open Dev.L46 in
  have hout : G.outDeg s = ∑ l : Fin ℓ → Bool, G.E.countP (fun e => e.1 = s ∧ e.2.2 = l) :=
    sum_lab G.E (fun e => e.1 = s)
  have hcard : ((Finset.univ.filter (fun p : (Fin ℓ → Bool) × Bool => (G.predictors p).succeeds s = true)).card : ℝ)
      = ∑ l : Fin ℓ → Bool, (1 + ((if G.EdgeExists (flipAt s (G.ind l)) l then 1 else 0)
              - (if G.EdgeExists s l then 1 else 0)) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Dev.L46.per_label G s l]
    simp only [HypercubeDigraph.predictors]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : (G.predictor l b).succeeds s = true <;> simp [h]
  have hdiff : ((G.inDeg s : ℝ) - (G.outDeg s : ℝ)) = ∑ l : Fin ℓ → Bool, ((if G.EdgeExists (flipAt s (G.ind l)) l then 1 else 0)
              - (if G.EdgeExists s l then 1 else 0) : ℝ) := by
    rw [hin, hout]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have := Dev.L46.diff_count G hG s l
    have h2 := congrArg (fun z : ℤ => (z : ℝ)) this
    push_cast at h2
    exact h2
  unfold famProb
  rw [hcard, Finset.sum_add_distrib, ← hdiff]
  simp [Fintype.card_prod, Fintype.card_fun, pow_succ]
  field_simp

end ComplexityUnpred.Catalytic
end

theorem solution : type_of% @ComplexityUnpred.Catalytic.chk_lemma_4_6 := @ComplexityUnpred.Catalytic.chk_lemma_4_6
