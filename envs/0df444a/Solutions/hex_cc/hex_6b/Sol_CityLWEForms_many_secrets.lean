-- Prove2me | solution 1 for CityLWEForms.many_secrets
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:26.843294+00:00
-- url     : https://prove2.me/submissions/48b1a4d9-d9e9-43e2-91a8-7b7c4e163750

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

namespace CityLWEForms

open Matrix

theorem prob_eq {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_nonneg' {Ω : Type} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

theorem prob_congr_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  simp only [prob_eq]
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by intro a ha; simpa [← h] using ha)
    (by intro a _ b _ hab; exact e.injective hab)
    (by intro b hb; exact ⟨e.symm b, by simpa [h] using hb, by simp⟩)

theorem prob_fst {Ω R : Type} [Fintype Ω] [Fintype R] [Nonempty R] (E : Ω → Prop) :
    prob (fun x : Ω × R => E x.1) = prob E := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : Ω × R => E x.1)) = (Finset.univ.filter E) ×ˢ Finset.univ := by
    ext x; simp
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  rw [mul_div_mul_right _ _ hR]

theorem prob_pull {Ω Ω' R : Type} [Fintype Ω] [Fintype Ω'] [Fintype R] [Nonempty R]
    (e : Ω ≃ Ω' × R) (F : Ω → Prop) (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω).1) :
    prob F = prob E :=
  (prob_congr_equiv e F _ h).trans (prob_fst E)

theorem prob_and_indep {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    prob (fun x : X × Y => P x.1 ∧ Q x.2) = prob P * prob Q := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : X × Y => P x.1 ∧ Q x.2)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext x; simp
  rw [h, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

theorem prob_le_add {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, F ω → G ω ∨ Bad ω) : prob F ≤ prob G + prob Bad := by
  classical
  simp only [prob_eq]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) ∪ (Finset.univ.filter Bad) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

theorem prob_mono {Ω : Type} [Fintype Ω] (F G : Ω → Prop) (h : ∀ ω, F ω → G ω) :
    prob F ≤ prob G := by
  classical
  simp only [prob_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  exact_mod_cast Finset.card_le_card this

theorem prob_abs_sub_le {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (F ω ↔ G ω)) : |prob F - prob G| ≤ prob Bad := by
  have h1 := prob_le_add F G Bad (fun ω hF => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).1 hF))
  have h2 := prob_le_add G F Bad (fun ω hG => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).2 hG))
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem prob_snd_le {C Ω : Type} [Fintype C] [Fintype Ω] (E : Ω → Prop) :
    prob (fun x : C × Ω => E x.2) ≤ prob E := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · have : prob (fun x : C × Ω => E x.2) = 0 := by
      simp only [prob_eq]; simp
    rw [this]; exact prob_nonneg' E
  · exact le_of_eq (prob_pull (Equiv.prodComm C Ω) _ E (fun ω => Iff.rfl))

theorem prob_exists_le_sum {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  classical
  simp only [prob_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter (fun ω => ∃ i, E i ω)) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card this).trans Finset.card_biUnion_le
  exact_mod_cast h2

/-- The `j`-th hybrid event on the joint coin space. -/
def hybEv {q n m k : ℕ} [NeZero q] {C : Type} (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q))
    (D : C → MInst q n m k → Bool) (j : ℕ) :
    C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) ×
      (Fin k → Fin m → ZMod q)) → Prop :=
  fun x => D x.1 (x.2.1, fun l => if l.val < j then x.2.2.2.2 l
    else x.2.1 *ᵥ σ.draw (x.2.2.1 l) + fun i => χ.draw (x.2.2.2.1 l i)) = true

theorem hyb_zero {q n m k : ℕ} [NeZero q] {C : Type} [Fintype C] (σ : Dist (Fin n → ZMod q))
    (χ : Dist (ZMod q)) (D : C → MInst q n m k → Bool) :
    prob (fun x : C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → σ.Ω) ×
      (Fin k → Fin m → χ.Ω)) => D x.1 (mlweReal σ χ m k x.2) = true) = prob (hybEv σ χ D 0) := by
  symm
  let e : C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) ×
      (Fin k → Fin m → ZMod q)) ≃
      (C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω))) ×
        (Fin k → Fin m → ZMod q) :=
    { toFun := fun x => ((x.1, (x.2.1, x.2.2.1, x.2.2.2.1)), x.2.2.2.2)
      invFun := fun y => (y.1.1, (y.1.2.1, y.1.2.2.1, y.1.2.2.2, y.2))
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl }
  apply prob_pull e
  intro x
  simp [hybEv, mlweReal, e]

theorem hyb_last {q n m k : ℕ} [NeZero q] {C : Type} [Fintype C] (σ : Dist (Fin n → ZMod q))
    (χ : Dist (ZMod q)) (D : C → MInst q n m k → Bool) :
    prob (fun x : C × MInst q n m k => D x.1 (id x.2) = true) = prob (hybEv σ χ D k) := by
  symm
  let e : C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) ×
      (Fin k → Fin m → ZMod q)) ≃
      (C × MInst q n m k) × ((Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω)) :=
    { toFun := fun x => ((x.1, (x.2.1, x.2.2.2.2)), (x.2.2.1, x.2.2.2.1))
      invFun := fun y => (y.1.1, (y.1.2.1, y.2.1, y.2.2, y.1.2.2))
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl }
  apply prob_pull e
  intro x
  simp [hybEv, e]

theorem hyb_real {q n m k : ℕ} [NeZero q] {C : Type} [Fintype C] (σ : Dist (Fin n → ZMod q))
    (χ : Dist (ZMod q)) (D : C → MInst q n m k → Bool) (j : Fin k) :
    prob (fun x : (C × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) × (Fin k → Fin m → ZMod q)) ×
      (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) =>
        hybRed σ χ j.val D x.1 (lweReal σ χ m x.2) = true) = prob (hybEv σ χ D j.val) := by
  classical
  let e : (C × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) × (Fin k → Fin m → ZMod q)) ×
      (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω)) ≃
      (C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) ×
        (Fin k → Fin m → ZMod q))) × (σ.Ω × (Fin m → χ.Ω)) :=
    { toFun := fun x => ((x.1.1, (x.2.1, Function.update x.1.2.1 j x.2.2.1,
          Function.update x.1.2.2.1 j x.2.2.2, x.1.2.2.2)), (x.1.2.1 j, x.1.2.2.1 j))
      invFun := fun y => ((y.1.1, Function.update y.1.2.2.1 j y.2.1,
          Function.update y.1.2.2.2.1 j y.2.2, y.1.2.2.2.2), (y.1.2.1, y.1.2.2.1 j, y.1.2.2.2.1 j))
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  apply prob_pull e
  rintro ⟨⟨c, S, E, U⟩, A, s, ε⟩
  simp only [hybEv, hybRed, lweReal, e, Equiv.coe_fn_mk]
  have : (fun l : Fin k => if l.val < j.val then U l else if l.val = j.val then
        A *ᵥ σ.draw s + (fun i => χ.draw (ε i))
      else A *ᵥ σ.draw (S l) + fun i => χ.draw (E l i)) =
      (fun l : Fin k => if l.val < j.val then U l else
        A *ᵥ σ.draw (Function.update S j s l) + fun i => χ.draw (Function.update E j ε l i)) := by
    funext l
    by_cases h1 : l.val < j.val
    · simp [h1]
    · by_cases h2 : l.val = j.val
      · have : l = j := Fin.ext h2
        subst this
        simp
      · have : l ≠ j := fun h => h2 (congrArg Fin.val h)
        simp [h1, h2, Function.update_of_ne this]
  rw [this]

theorem hyb_ideal {q n m k : ℕ} [NeZero q] {C : Type} [Fintype C] (σ : Dist (Fin n → ZMod q))
    (χ : Dist (ZMod q)) (D : C → MInst q n m k → Bool) (j : Fin k) :
    prob (fun x : (C × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) × (Fin k → Fin m → ZMod q)) ×
      Inst q n m => hybRed σ χ j.val D x.1 (id x.2) = true) = prob (hybEv σ χ D (j.val + 1)) := by
  classical
  let e : (C × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) × (Fin k → Fin m → ZMod q)) ×
      Inst q n m ≃
      (C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin k → σ.Ω) × (Fin k → Fin m → χ.Ω) ×
        (Fin k → Fin m → ZMod q))) × (Fin m → ZMod q) :=
    { toFun := fun x => ((x.1.1, (x.2.1, x.1.2.1, x.1.2.2.1,
          Function.update x.1.2.2.2 j x.2.2)), x.1.2.2.2 j)
      invFun := fun y => ((y.1.1, y.1.2.2.1, y.1.2.2.2.1,
          Function.update y.1.2.2.2.2 j y.2), (y.1.2.1, y.1.2.2.2.2 j))
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  apply prob_pull e
  rintro ⟨⟨c, S, E, U⟩, A, b⟩
  simp only [hybEv, hybRed, e, Equiv.coe_fn_mk, id]
  have : (fun l : Fin k => if l.val < j.val then U l else if l.val = j.val then b
      else A *ᵥ σ.draw (S l) + fun i => χ.draw (E l i)) =
      (fun l : Fin k => if l.val < j.val + 1 then Function.update U j b l else
        A *ᵥ σ.draw (S l) + fun i => χ.draw (E l i)) := by
    funext l
    by_cases h1 : l.val < j.val
    · have : l ≠ j := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      have h3 : l.val < j.val + 1 := by omega
      simp [h1, h3, Function.update_of_ne this]
    · by_cases h2 : l.val = j.val
      · have : l = j := Fin.ext h2
        subst this
        simp
      · have h3 : ¬ l.val < j.val + 1 := by omega
        simp [h1, h2, h3]
  rw [this]

theorem many_secrets_aux {q n m k : ℕ} [NeZero q] {C : Type} [Fintype C]
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (D : C → MInst q n m k → Bool) :
    advMLWE σ χ D ≤ ∑ j : Fin k, advLWE σ χ (hybRed σ χ j.val D) := by
  have hL : advMLWE σ χ D = |prob (hybEv σ χ D 0) - prob (hybEv σ χ D k)| := by
    unfold advMLWE adv
    rw [hyb_zero, hyb_last σ χ D]
  have hR : ∀ j : Fin k, advLWE σ χ (hybRed σ χ j.val D) =
      |prob (hybEv σ χ D j.val) - prob (hybEv σ χ D (j.val + 1))| := by
    intro j
    unfold advLWE adv
    rw [hyb_real, hyb_ideal]
  rw [hL, Finset.sum_congr rfl (fun j _ => hR j),
    Fin.sum_univ_eq_sum_range (fun j => |prob (hybEv σ χ D j) - prob (hybEv σ χ D (j + 1))|) k,
    ← Finset.sum_range_sub' (fun j => prob (hybEv σ χ D j)) k]
  exact Finset.abs_sum_le_sum_abs _ _

end CityLWEForms

open CityLWEForms Matrix in
theorem solution {q n m k : ℕ} [NeZero q] {C : Type} [Fintype C]
    (σ : CityLWEForms.Dist (Fin n → ZMod q)) (χ : CityLWEForms.Dist (ZMod q)) (D : C → MInst q n m k → Bool) :
    advMLWE σ χ D ≤ ∑ j : Fin k, advLWE σ χ (hybRed σ χ j.val D) :=
  CityLWEForms.many_secrets_aux σ χ D
