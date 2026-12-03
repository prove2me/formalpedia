-- Prove2me | solution 1 for CityPRG.stretch
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T23:29:21.009504+00:00
-- url     : https://prove2.me/submissions/7d9c0692-313a-4c82-80c9-dc6fa2264184

import Mathlib
import Definitions.hex_13.hex_66.Def_CityPRG

namespace CityPRG

open Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (fun w => by simp)

lemma prob_congr {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_split {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob E = prob (fun w => E w ∧ F w) + prob (fun w => E w ∧ ¬ F w) := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  congr 1
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
  · congr 2; ext w; by_cases h : F w <;> simp [h]
  · rw [Finset.disjoint_left]; intro w h1 h2; simp at h1 h2; exact h2.2 h1.2

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  classical
  rw [prob_eq_card]
  have : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  field_simp

lemma prob_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  have h := prob_split (fun _ : Ω => True) E
  rw [prob_true] at h
  simp only [true_and] at h
  linarith

/-- an involution that negates an event makes it have probability `1/2`. -/
lemma prob_half {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (σ : Ω ≃ Ω)
    (h : ∀ w, E (σ w) ↔ ¬ E w) : prob E = 1 / 2 := by
  have h1 := prob_equiv σ E
  rw [prob_congr _ _ h, prob_compl] at h1
  linarith

lemma prob_dummy {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (E : X → Prop) :
    prob (fun p : X × Y => E p.1) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card]
  have : (univ.filter (fun p : X × Y => E p.1)) = (univ.filter E) ×ˢ (univ : Finset Y) := by
    ext p; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

/-- flip bit `i` of a string. -/
def flip {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun y := Function.update y i (!y i)
  invFun y := Function.update y i (!y i)
  left_inv y := by funext j; by_cases h : j = i <;> simp [Function.update, h]
  right_inv y := by funext j; by_cases h : j = i <;> simp [Function.update, h]

lemma flip_self {n : ℕ} (i : Fin n) (y : Fin n → Bool) : flip i y i = !y i := by
  simp [flip]

lemma flip_ne {n : ℕ} (i j : Fin n) (h : j ≠ i) (y : Fin n → Bool) : flip i y j = y j := by
  simp [flip, Function.update, h]

end CityPRG


namespace CityPRG

open Finset

variable {s m : ℕ} (G₁ : (Fin s → Bool) → Fin (s + 1) → Bool) (D : Dist m)

/-- hybrid `t`: the first `t` bits uniform, then the iterated generator from a uniform state. -/
noncomputable def Hs (t : ℕ) : ℝ :=
  prob (fun p : (D.Ω × (Fin m → Bool)) × (Fin s → Bool) =>
    D.run p.1.1 (fun k => if k.val < t then p.1.2 k else G₁ (stateAt G₁ p.2 (k.val - t)) 0) = true)

lemma stateAt_succ (x : Fin s → Bool) (a : ℕ) :
    stateAt G₁ x (a + 1) = stateAt G₁ (fun t => G₁ x t.succ) a := rfl

lemma str_real (j : Fin m) :
    prob (fun p : (stretchRed G₁ D j).Ω × (Fin s → Bool) =>
      (stretchRed G₁ D j).run p.1 (G₁ p.2) = true) = Hs G₁ D j.val := by
  unfold Hs
  apply prob_congr
  rintro ⟨⟨ω, u⟩, x⟩
  show D.run ω _ = true ↔ D.run ω _ = true
  have : (fun k : Fin m => if k.val < j.val then u k else if k.val = j.val then G₁ x 0
      else G₁ (stateAt G₁ (fun t => G₁ x t.succ) (k.val - j.val - 1)) 0) =
      (fun k : Fin m => if k.val < j.val then u k else G₁ (stateAt G₁ x (k.val - j.val)) 0) := by
    funext k
    by_cases h1 : k.val < j.val
    · simp [h1]
    · by_cases h2 : k.val = j.val
      · simp [h1, h2, stateAt]
      · simp only [h1, h2, if_false]
        have hc : k.val - j.val = (k.val - j.val - 1) + 1 := by omega
        conv_rhs => rw [hc]
        rfl
  simp only [stretchRed]
  rw [this]

lemma str_unif (j : Fin m) :
    prob (fun p : (stretchRed G₁ D j).Ω × (Fin (s + 1) → Bool) =>
      (stretchRed G₁ D j).run p.1 p.2 = true) = Hs G₁ D (j.val + 1) := by
  let e : (D.Ω × (Fin m → Bool)) × (Fin (s + 1) → Bool) ≃
      ((D.Ω × (Fin m → Bool)) × (Fin s → Bool)) × Bool :=
    { toFun := fun p => (((p.1.1, Function.update p.1.2 j (p.2 0)), Fin.tail p.2), p.1.2 j)
      invFun := fun p => ((p.1.1.1, Function.update p.1.1.2 j p.2),
        Fin.cons (p.1.1.2 j) p.1.2)
      left_inv := fun p => by
        obtain ⟨⟨ω, u⟩, z⟩ := p
        simp only [Function.update_idem, Function.update_self, Function.update_eq_self,
          Fin.cons_self_tail]
      right_inv := fun p => by
        obtain ⟨⟨⟨ω, u⟩, x⟩, b⟩ := p
        simp only [Fin.cons_zero, Fin.tail_cons, Function.update_idem, Function.update_self,
          Function.update_eq_self] }
  unfold Hs
  rw [← prob_dummy (Y := Bool) (fun p : (D.Ω × (Fin m → Bool)) × (Fin s → Bool) =>
    D.run p.1.1 (fun k => if k.val < j.val + 1 then p.1.2 k
      else G₁ (stateAt G₁ p.2 (k.val - (j.val + 1))) 0) = true)]
  refine Eq.trans ?_ (prob_equiv e _)
  apply prob_congr
  rintro ⟨⟨ω, u⟩, z⟩
  show D.run ω (fun k : Fin m => if k.val < j.val then u k else if k.val = j.val then z 0
      else G₁ (stateAt G₁ (fun t => z t.succ) (k.val - j.val - 1)) 0) = true ↔
    D.run ω (fun k : Fin m => if k.val < j.val + 1 then Function.update u j (z 0) k
        else G₁ (stateAt G₁ (Fin.tail z) (k.val - (j.val + 1))) 0) = true
  have : (fun k : Fin m => if k.val < j.val then u k else if k.val = j.val then z 0
      else G₁ (stateAt G₁ (fun t => z t.succ) (k.val - j.val - 1)) 0) =
      (fun k : Fin m => if k.val < j.val + 1 then Function.update u j (z 0) k
        else G₁ (stateAt G₁ (Fin.tail z) (k.val - (j.val + 1))) 0) := by
    funext k
    by_cases h1 : k.val < j.val
    · have h2 : k.val < j.val + 1 := by omega
      have h3 : k ≠ j := fun h => by subst h; omega
      simp [h1, h2, h3]
    · by_cases h2 : k.val = j.val
      · have h3 : k = j := Fin.ext h2
        subst h3; simp
      · have h4 : ¬ k.val < j.val + 1 := by omega
        simp only [h1, h2, h4, if_false]
        rw [show k.val - (j.val + 1) = k.val - j.val - 1 by omega]
        rfl
  rw [this]

lemma Hs_0 : Hs G₁ D 0 = prob (fun p : D.Ω × (Fin s → Bool) =>
    D.run p.1 (iterG G₁ m p.2) = true) := by
  let e : (D.Ω × (Fin s → Bool)) × (Fin m → Bool) ≃ (D.Ω × (Fin m → Bool)) × (Fin s → Bool) :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Hs
  rw [← prob_equiv e]
  refine Eq.trans ?_ (prob_dummy (Y := Fin m → Bool)
    (fun p : D.Ω × (Fin s → Bool) => D.run p.1 (iterG G₁ m p.2) = true))
  apply prob_congr
  rintro ⟨⟨ω, x⟩, u⟩
  show D.run ω (fun k : Fin m => if k.val < 0 then u k else G₁ (stateAt G₁ x (k.val - 0)) 0)
    = true ↔ D.run ω (iterG G₁ m x) = true
  have : (fun k : Fin m => if k.val < 0 then u k else G₁ (stateAt G₁ x (k.val - 0)) 0) =
      iterG G₁ m x := by
    funext k; simp [iterG]
  rw [this]

lemma Hs_m : Hs G₁ D m = prob (fun p : D.Ω × (Fin m → Bool) => D.run p.1 p.2 = true) := by
  unfold Hs
  refine Eq.trans ?_ (prob_dummy (Y := Fin s → Bool)
    (fun p : D.Ω × (Fin m → Bool) => D.run p.1 p.2 = true))
  apply prob_congr
  rintro ⟨⟨ω, u⟩, x⟩
  show D.run ω _ = true ↔ D.run ω _ = true
  have : (fun k : Fin m => if k.val < m then u k else G₁ (stateAt G₁ x (k.val - m)) 0) = u := by
    funext k; simp [k.isLt]
  rw [this]

theorem stretch' : advPRG (iterG G₁ m) D ≤ ∑ j : Fin m, advPRG G₁ (stretchRed G₁ D j) := by
  have htel : ∑ j : Fin m, (Hs G₁ D j.val - Hs G₁ D (j.val + 1)) = Hs G₁ D 0 - Hs G₁ D m := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Hs G₁ D i - Hs G₁ D (i + 1)) m]
    exact Finset.sum_range_sub' (Hs G₁ D) m
  unfold advPRG
  rw [← Hs_0 G₁ D, ← Hs_m G₁ D, ← htel]
  refine (Finset.abs_sum_le_sum_abs (fun j : Fin m => Hs G₁ D j.val - Hs G₁ D (j.val + 1))
    univ).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [str_real, str_unif]

end CityPRG

open CityPRG in
theorem solution {s m : ℕ} (G₁ : (Fin s → Bool) → Fin (s + 1) → Bool) (D : Dist m) :
    advPRG (iterG G₁ m) D ≤ ∑ j : Fin m, advPRG G₁ (stretchRed G₁ D j) :=
  CityPRG.stretch' G₁ D
