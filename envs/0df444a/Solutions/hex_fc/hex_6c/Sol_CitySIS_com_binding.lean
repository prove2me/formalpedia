-- Prove2me | solution 1 for CitySIS.com_binding
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:32.415157+00:00
-- url     : https://prove2.me/submissions/d34d7905-1010-4e68-a2ab-e442544535aa

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySISSol
open CitySIS
open Classical Matrix

section Prob
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

lemma prob_eq (E : Ω → Prop) :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

lemma prob_eq_sum (E : Ω → Prop) :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  rw [prob_eq, Finset.card_filter]; push_cast; rfl

lemma prob_nonneg (E : Ω → Prop) : 0 ≤ prob E := by
  rw [prob_eq]; positivity

lemma prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : prob E ≤ prob F := by
  rw [prob_eq, prob_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun a _ => h a))

lemma prob_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma prob_union_le {E F G : Ω → Prop} (h : ∀ ω, E ω → F ω ∨ G ω) :
    prob E ≤ prob F + prob G := by
  rw [prob_eq, prob_eq, prob_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have : Finset.univ.filter E ⊆ Finset.univ.filter F ∪ Finset.univ.filter G := by
    intro ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact h ω
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)

lemma prob_equiv (e : Ω ≃ Ω') (E : Ω' → Prop) : prob (fun ω => E (e ω)) = prob E := by
  rw [prob_eq, prob_eq, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

/-- An event on which `f` is injective has probability at most `|Ω'| / |Ω|`. -/
lemma prob_le_of_injOn {E : Ω → Prop} (f : Ω → Ω')
    (hf : ∀ a b, E a → E b → f a = f b → a = b) :
    prob E ≤ (Fintype.card Ω' : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [prob_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have : (Finset.univ.filter E).card ≤ (Finset.univ : Finset Ω').card := by
    apply Finset.card_le_card_of_injOn f (by simp)
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    exact hf a b ha hb hab
  exact_mod_cast this

lemma prob_prod {R : Type*} [Fintype R] (E : Ω × R → Prop) :
    prob E = (∑ ω, prob (fun r => E (ω, r))) / (Fintype.card Ω : ℝ) := by
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  simp_rw [prob_eq_sum]
  rw [← Finset.sum_div, div_div]
  push_cast
  rw [mul_comm]

lemma prob_prod_le {R : Type*} [Fintype R] (E : Ω × R → Prop) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ ω, prob (fun r => E (ω, r)) ≤ c) : prob E ≤ c := by
  rw [prob_prod]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · simp [h0, hc]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc ∑ ω, prob (fun r => E (ω, r)) ≤ ∑ _ω : Ω, c := Finset.sum_le_sum fun ω _ => h ω
      _ = c * Fintype.card Ω := by simp [mul_comm]

lemma prob_fst {R : Type*} [Fintype R] [Nonempty R] (E : Ω → Prop) :
    prob (fun w : Ω × R => E w.1) = prob E := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have h1 : ∀ x : Ω, (∑ _r : R, if E x then (1:ℝ) else 0) =
      Fintype.card R * (if E x then 1 else 0) := fun x => by simp
  show (∑ x : Ω, ∑ _r : R, if E x then (1:ℝ) else 0) / _ = _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.mul_sum]
  have : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

end Prob

section Vec
set_option linter.unusedSectionVars false
variable {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma zvec_sub (z w : ι → ℤ) : (zvec (z - w) : ι → ZMod q) = zvec z - zvec w := by
  funext j; simp [zvec]

lemma zvec_bint (x : ι → Bool) : (zvec (bint x) : ι → ZMod q) = bvec x := by
  funext j; simp only [zvec, bint, bvec]; split_ifs <;> simp

lemma bint_injective : Function.Injective (bint : (ι → Bool) → ι → ℤ) := by
  intro x y h
  funext j
  have := congrFun h j
  simp only [bint] at this
  cases hx : x j <;> cases hy : y j <;> simp_all

lemma abs_bint_sub_le (x y : ι → Bool) (j : ι) : |(bint x - bint y) j| ≤ 1 := by
  simp only [Pi.sub_apply, bint]
  split_ifs <;> simp

lemma abs_bint_le (x : ι → Bool) (j : ι) : |bint x j| ≤ 1 := by
  simp only [bint]
  split_ifs <;> simp

/-- A collision of `f_A` is the same as an `SIS_1` solution `x - x'`. -/
lemma collision_iff (A : Mat q n ι) (x y : ι → Bool) :
    (x ≠ y ∧ ajtai A x = ajtai A y) ↔ IsSIS 1 A (bint x - bint y) := by
  unfold IsSIS ajtai
  rw [zvec_sub, zvec_bint, zvec_bint, Matrix.mulVec_sub, sub_eq_zero, sub_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (bint_injective h), fun j => by exact_mod_cast abs_bint_sub_le x y j, h2⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨fun h => h1 (by rw [h]), h2⟩

end Vec

end CitySISSol

namespace CitySISSol
open CitySIS
open Classical Matrix

theorem cr_eq_sis {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : CRAdv q n ι) :
    advCR C = advSIS 1 (crRed C) := by
  unfold advCR advSIS
  exact prob_congr (fun w => collision_iff _ _ _)

theorem sis_le_cr {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : SISAdv q n ι) :
    advSIS 1 B ≤ advCR (sisRed B) := by
  unfold advCR advSIS
  refine prob_mono (fun w h => ?_)
  rw [collision_iff]
  have hz : bint ((sisRed B).run w.1 w.2).1 - bint ((sisRed B).run w.1 w.2).2 = B.run w.1 w.2 := by
    funext j
    have hj := h.2.1 j
    rw [abs_le] at hj
    have : B.run w.1 w.2 j = -1 ∨ B.run w.1 w.2 j = 0 ∨ B.run w.1 w.2 j = 1 := by omega
    rcases this with h1 | h1 | h1 <;> simp [bint, sisRed, h1]
  rw [hz]
  exact h

theorem sis_total {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : q ^ n < 2 ^ Fintype.card ι) (A : Mat q n ι) :
    ∃ z : ι → ℤ, IsSIS 1 A z := by
  have hc : Fintype.card (Fin n → ZMod q) < Fintype.card (ι → Bool) := by
    simpa [ZMod.card] using h
  obtain ⟨x, y, hxy, hA⟩ := Fintype.exists_ne_map_eq_of_card_lt (ajtai A) hc
  exact ⟨_, (collision_iff A x y).1 ⟨hxy, hA⟩⟩

theorem com_binding {q n : ℕ} [NeZero q] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (C : BindAdv q n ι₁ ι₂) :
    advBind C ≤ advSIS 1 (crRed (bindRed C)) := by
  unfold advBind advSIS
  refine prob_mono (fun w h => ?_)
  refine (collision_iff _ _ _).1 ⟨fun he => h.1 ?_, h.2⟩
  have := congrArg (fun f => f ∘ Sum.inl) he
  simpa [bindRed] using this

lemma card_ratio_le {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W M : Type*) [Fintype W] [Fintype M] :
    (Fintype.card (W × M × (Fin n → ZMod q)) : ℝ) / Fintype.card (W × M × (ι → Bool)) ≤
      (q : ℝ) ^ n / 2 ^ Fintype.card ι := by
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  by_cases hW : (Fintype.card W : ℝ) = 0
  · simp [hW]; positivity
  by_cases hM : (Fintype.card M : ℝ) = 0
  · simp [hM]; positivity
  rw [mul_div_mul_left _ _ hW, mul_div_mul_left _ _ hM]

theorem ow_le_cr {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : OWAdv q n ι) :
    advOW I ≤ advCR (owRed I) + (q : ℝ) ^ n / 2 ^ Fintype.card ι := by
  unfold advOW advCR
  let e : I.Ω × Mat q n ι × (ι → Bool) ≃ (I.Ω × (ι → Bool)) × Mat q n ι :=
    ⟨fun w => ((w.1, w.2.2), w.2.1), fun w => (w.1.1, w.2, w.1.2), fun _ => rfl, fun _ => rfl⟩
  have hCR : prob (fun w : (owRed I).Ω × Mat q n ι =>
      ((owRed I).run w.1 w.2).1 ≠ ((owRed I).run w.1 w.2).2 ∧
        ajtai w.2 ((owRed I).run w.1 w.2).1 = ajtai w.2 ((owRed I).run w.1 w.2).2) =
      prob (fun w : I.Ω × Mat q n ι × (ι → Bool) =>
        w.2.2 ≠ I.run w.1 w.2.1 (ajtai w.2.1 w.2.2) ∧
          ajtai w.2.1 w.2.2 = ajtai w.2.1 (I.run w.1 w.2.1 (ajtai w.2.1 w.2.2))) :=
    (prob_equiv e (fun w : (I.Ω × (ι → Bool)) × Mat q n ι =>
      ((owRed I).run w.1 w.2).1 ≠ ((owRed I).run w.1 w.2).2 ∧
        ajtai w.2 ((owRed I).run w.1 w.2).1 = ajtai w.2 ((owRed I).run w.1 w.2).2)).symm
  rw [hCR]
  refine (prob_union_le (F := fun w : I.Ω × Mat q n ι × (ι → Bool) =>
        w.2.2 ≠ I.run w.1 w.2.1 (ajtai w.2.1 w.2.2) ∧
          ajtai w.2.1 w.2.2 = ajtai w.2.1 (I.run w.1 w.2.1 (ajtai w.2.1 w.2.2)))
    (G := fun w : I.Ω × Mat q n ι × (ι → Bool) =>
    w.2.2 = I.run w.1 w.2.1 (ajtai w.2.1 w.2.2)) (fun w h => ?_)).trans ?_
  · by_cases hx : w.2.2 = I.run w.1 w.2.1 (ajtai w.2.1 w.2.2)
    · exact Or.inr hx
    · exact Or.inl ⟨hx, h.symm⟩
  · refine add_le_add le_rfl ((prob_le_of_injOn
      (fun w : I.Ω × Mat q n ι × (ι → Bool) => (w.1, w.2.1, ajtai w.2.1 w.2.2)) ?_).trans
      (card_ratio_le _ _))
    rintro ⟨ω, A, x⟩ ⟨ω', A', x'⟩ ha hb hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl, h3⟩ := hab
    simp only at ha hb
    rw [ha, hb, h3]

end CitySISSol

open CitySIS in
theorem solution {q n : ℕ} [NeZero q] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (C : BindAdv q n ι₁ ι₂) :
    advBind C ≤ advSIS 1 (crRed (bindRed C)) :=
  CitySISSol.com_binding C
