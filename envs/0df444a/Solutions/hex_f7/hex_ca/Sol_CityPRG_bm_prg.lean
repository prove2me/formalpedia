-- Prove2me | solution 1 for CityPRG.bm_prg
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T23:29:22.215237+00:00
-- url     : https://prove2.me/submissions/2f3564c0-8d9e-4d7f-87a5-fb6192275ab6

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

lemma pre_flip {n : ℕ} (i : Fin n) (y : Fin n → Bool) : pre (flip i y) i = pre y i := by
  funext j
  simp only [pre]
  apply flip_ne
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma bool_eq_not (a b : Bool) : (a = !b) ↔ ¬ (a = b) := by
  cases a <;> cases b <;> simp

theorem nb_converse' {S : Type} [Fintype S] [Nonempty S] {n : ℕ}
    (G : S → Fin n → Bool) (i : Fin n) (P : Pred i.val) :
    advNB G i P = advPRG G (nbDist i P) := by
  unfold advNB advPRG
  have hU : prob (fun p : (nbDist i P).Ω × (Fin n → Bool) => (nbDist i P).run p.1 p.2 = true) =
      1 / 2 := by
    apply prob_half _ (Equiv.prodCongr (Equiv.refl _) (flip i))
    rintro ⟨ω, y⟩
    show decide (P.guess ω (pre (flip i y) i) = flip i y i) = true ↔
      ¬ decide (P.guess ω (pre y i) = y i) = true
    rw [pre_flip, flip_self, decide_eq_true_eq, decide_eq_true_eq]
    exact bool_eq_not _ _
  rw [hU]
  congr 2
  apply prob_congr
  intro w
  simp [nbDist]

/-! ## Yao's hybrids -/

/-- the hybrid string: first `t` bits from `y`, the rest from `r`. -/
def hyb {n : ℕ} (t : ℕ) (y r : Fin n → Bool) : Fin n → Bool :=
  fun j => if j.val < t then y j else r j

variable {S : Type} [Fintype S] [Nonempty S] {n : ℕ} (G : S → Fin n → Bool) (D : Dist n)

noncomputable def Hy (t : ℕ) : ℝ :=
  prob (fun p : (D.Ω × (Fin n → Bool)) × S => D.run p.1.1 (hyb t (G p.2) p.1.2) = true)

lemma yao_string (i : Fin n) (r : Fin n → Bool) (x : S) :
    (fun j : Fin n => if h : j.val < i.val then pre (G x) i ⟨j.val, h⟩ else r j) =
      hyb i.val (G x) r := by
  funext j
  simp only [hyb, pre]
  split_ifs <;> rfl

lemma hyb_succ_eq (i : Fin n) (y r : Fin n → Bool) (h : r i = y i) :
    hyb (i.val + 1) y r = hyb i.val y r := by
  funext j
  simp only [hyb]
  by_cases h1 : j.val < i.val
  · have : j.val < i.val + 1 := by omega
    simp [h1, this]
  · by_cases h2 : j = i
    · subst h2; simp [h]
    · have : ¬ j.val < i.val + 1 := by
        intro h3
        apply h2; ext; omega
      simp [h1, this]

lemma hyb_succ_flip (i : Fin n) (y r : Fin n → Bool) :
    hyb (i.val + 1) y (flip i r) = hyb (i.val + 1) y r := by
  funext j
  simp only [hyb]
  split_ifs with h1
  · rfl
  · apply flip_ne
    intro h2; subst h2; omega

lemma yao_step (i : Fin n) :
    prob (fun p : (yaoPred D i).Ω × S =>
      (yaoPred D i).guess p.1 (pre (G p.2) i) = G p.2 i) =
      1 / 2 + Hy G D (i.val + 1) - Hy G D i.val := by
  -- events on `((ω, r), x)`
  set Di : (D.Ω × (Fin n → Bool)) × S → Prop :=
    fun p => D.run p.1.1 (hyb i.val (G p.2) p.1.2) = true with hDi
  set Di1 : (D.Ω × (Fin n → Bool)) × S → Prop :=
    fun p => D.run p.1.1 (hyb (i.val + 1) (G p.2) p.1.2) = true with hDi1
  set EqB : (D.Ω × (Fin n → Bool)) × S → Prop := fun p => p.1.2 i = G p.2 i with hEq
  let σ : (D.Ω × (Fin n → Bool)) × S ≃ (D.Ω × (Fin n → Bool)) × S :=
    Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (flip i)) (Equiv.refl _)
  have hC : prob (fun p : (yaoPred D i).Ω × S =>
      (yaoPred D i).guess p.1 (pre (G p.2) i) = G p.2 i) =
      prob (fun p => Di p ∧ EqB p) + prob (fun p => ¬ Di p ∧ ¬ EqB p) := by
    refine (prob_split _ EqB).trans ?_
    congr 1
    · apply prob_congr; intro p
      simp only [yaoPred, yao_string, hDi, hEq]
      by_cases h1 : D.run p.1.1 (hyb i.val (G p.2) p.1.2) = true <;> simp [h1] <;>
        cases p.1.2 i <;> cases G p.2 i <;> simp
    · apply prob_congr; intro p
      simp only [yaoPred, yao_string, hDi, hEq]
      by_cases h1 : D.run p.1.1 (hyb i.val (G p.2) p.1.2) = true <;> simp [h1] <;>
        cases p.1.2 i <;> cases G p.2 i <;> simp
  have hNE : prob (fun p => ¬ EqB p) = 1 / 2 := by
    apply prob_half _ σ
    rintro ⟨⟨ω, r⟩, x⟩
    show ¬ flip i r i = G x i ↔ ¬ ¬ r i = G x i
    rw [flip_self, not_not]
    cases r i <;> cases G x i <;> simp
  have hNE2 : prob (fun p => ¬ EqB p) = prob (fun p => Di p ∧ ¬ EqB p) +
      prob (fun p => ¬ Di p ∧ ¬ EqB p) := by
    refine (prob_split _ Di).trans ?_
    congr 1 <;> apply prob_congr <;> intro p <;> tauto
  have hA : prob (fun p => Di p ∧ EqB p) = prob (fun p => Di1 p ∧ EqB p) := by
    apply prob_congr; intro p
    simp only [hDi, hDi1, hEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [hyb_succ_eq i _ _ h2]; exact h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← hyb_succ_eq i _ _ h2]; exact h1, h2⟩
  have hB : prob (fun p => Di1 p ∧ ¬ EqB p) = prob (fun p => Di1 p ∧ EqB p) := by
    refine Eq.trans ?_ (prob_equiv σ _)
    apply prob_congr
    rintro ⟨⟨ω, r⟩, x⟩
    show (D.run ω (hyb (i.val + 1) (G x) r) = true ∧ ¬ r i = G x i) ↔
      (D.run ω (hyb (i.val + 1) (G x) (flip i r)) = true ∧ flip i r i = G x i)
    rw [hyb_succ_flip, flip_self]
    cases r i <;> cases G x i <;> simp
  have h1 : Hy G D (i.val + 1) = prob (fun p => Di1 p ∧ EqB p) + prob (fun p => Di1 p ∧ ¬ EqB p) :=
    prob_split Di1 EqB
  have h0 : Hy G D i.val = prob (fun p => Di p ∧ EqB p) + prob (fun p => Di p ∧ ¬ EqB p) :=
    prob_split Di EqB
  rw [hC]
  linarith

lemma Hy_n : Hy G D n = prob (fun p : D.Ω × S => D.run p.1 (G p.2) = true) := by
  let e : (D.Ω × S) × (Fin n → Bool) ≃ (D.Ω × (Fin n → Bool)) × S :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Hy
  rw [← prob_equiv e]
  refine Eq.trans ?_ (prob_dummy (Y := Fin n → Bool) (fun p : D.Ω × S => D.run p.1 (G p.2) = true))
  apply prob_congr
  rintro ⟨⟨ω, x⟩, r⟩
  have : hyb n (G x) r = G x := by funext j; simp [hyb, j.isLt]
  show D.run ω (hyb n (G x) r) = true ↔ D.run ω (G x) = true
  rw [this]

lemma Hy_0 : Hy G D 0 = prob (fun p : D.Ω × (Fin n → Bool) => D.run p.1 p.2 = true) := by
  unfold Hy
  refine Eq.trans ?_ (prob_dummy (Y := S)
    (fun p : D.Ω × (Fin n → Bool) => D.run p.1 p.2 = true))
  apply prob_congr
  rintro ⟨⟨ω, r⟩, x⟩
  have : hyb 0 (G x) r = r := by funext j; simp [hyb]
  show D.run ω (hyb 0 (G x) r) = true ↔ D.run ω r = true
  rw [this]

theorem yao' : advPRG G D ≤ ∑ i : Fin n, advNB G i (yaoPred D i) := by
  have htel : ∑ i : Fin n, (Hy G D (i.val + 1) - Hy G D i.val) = Hy G D n - Hy G D 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Hy G D (i + 1) - Hy G D i) n]
    exact Finset.sum_range_sub (Hy G D) n
  unfold advPRG
  rw [← Hy_n G D, ← Hy_0 G D, ← htel]
  refine (Finset.abs_sum_le_sum_abs (fun i : Fin n => Hy G D (i.val + 1) - Hy G D i.val)
    univ).trans (Finset.sum_le_sum (fun i _ => ?_))
  unfold advNB
  rw [yao_step]
  apply le_of_eq
  congr 1
  ring

end CityPRG


namespace CityPRG

open Finset

variable {X : Type} [Fintype X] [Nonempty X] (f : X → X) (hf : Function.Bijective f)
  (h : X → Bool)

lemma iter_comb (a b : ℕ) (x : X) : f^[a] (f (f^[b] x)) = f^[a + 1 + b] x := by
  rw [← Function.iterate_succ_apply' f b x, ← Function.iterate_add_apply]
  congr 1; omega

include hf in
theorem bm_nb' {m : ℕ} (i : Fin m) (P : Pred i.val) :
    advNB (bmGen f h m) i P = advHC f h (bmRed f h i P) := by
  unfold advNB advHC
  congr 2
  let φ : X ≃ X := Equiv.ofBijective _ (hf.iterate (m - 1 - i.val))
  let e : P.Ω × X ≃ P.Ω × X := Equiv.prodCongr (Equiv.refl _) φ
  refine Eq.trans ?_ (prob_equiv e _)
  apply prob_congr
  rintro ⟨ω, x⟩
  show P.guess ω (pre (bmGen f h m x) i) = bmGen f h m x i ↔
    P.guess ω (fun j => h (f^[i.val - 1 - j.val] (f (f^[m - 1 - i.val] x)))) =
      h (f^[m - 1 - i.val] x)
  have hp : (fun j : Fin i.val => h (f^[i.val - 1 - j.val] (f (f^[m - 1 - i.val] x)))) =
      pre (bmGen f h m x) i := by
    funext j
    simp only [pre, bmGen]
    rw [iter_comb]
    congr 2
    have := j.isLt; have := i.isLt
    omega
  rw [hp]
  rfl

include hf in
theorem bm_prg' {m : ℕ} (D : Dist m) :
    advPRG (bmGen f h m) D ≤ ∑ i : Fin m, advHC f h (bmRed f h i (yaoPred D i)) := by
  refine (yao' (bmGen f h m) D).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact bm_nb' f hf h i _

end CityPRG

open CityPRG in
theorem solution {X : Type} [Fintype X] [Nonempty X] (f : X → X) (hf : Function.Bijective f)
    (h : X → Bool)
    {m : ℕ} (D : Dist m) :
    advPRG (bmGen f h m) D ≤ ∑ i : Fin m, advHC f h (bmRed f h i (yaoPred D i)) :=
  CityPRG.bm_prg' f hf h D
