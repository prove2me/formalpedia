-- Prove2me | solution 1 for CitySIS.sis_le_lwe
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:34.648809+00:00
-- url     : https://prove2.me/submissions/787b5904-9271-4477-9d78-72034a5a3506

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

/-!
Leftover hash lemma, counting core (Mathlib only, no project definitions).

* `LHLCore.card_fiber_mul`: a map `f : Ω → G` into a finite additive group that is equivariant
  under shifts has all fibres of size `|Ω| / |G|`.
* `LHLCore.lhl_sum`: for a family `h : K → X → Y` with collision probability at most `1 / |Y|`
  for every pair `x ≠ x'`, the `ℓ₁` distance between the joint distribution of `(k, h k x)` and
  the uniform distribution on `K × Y` is at most `√(|Y| / |X|)`.
* `LHLCore.tv_event`: for `d` summing to zero, `|∑_{a ∈ S} d a| ≤ (1/2) ∑ |d a|`.
-/

namespace LHLCore
open Finset

theorem card_fiber_mul {Ω G : Type*} [Fintype Ω] [Fintype G] [DecidableEq G] [AddGroup G]
    (f : Ω → G) (hshift : ∀ t : G, ∃ e : Ω ≃ Ω, ∀ b, f (e b) = f b + t) (t : G) :
    (univ.filter (fun b => f b = t)).card * Fintype.card G = Fintype.card Ω := by
  have h0 : ∀ t : G, (univ.filter (fun b => f b = t)).card =
      (univ.filter (fun b => f b = 0)).card := by
    intro t
    obtain ⟨e, he⟩ := hshift t
    symm
    exact Finset.card_equiv e (by intro b; simp [he])
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset Ω)) (t := (univ : Finset G))
    (f := f) (fun _ _ => mem_univ _)
  rw [Finset.card_univ, Finset.sum_congr rfl (fun b _ => h0 b)] at this
  rw [h0 t, this]
  simp [mul_comm]

theorem tv_event {α : Type*} [Fintype α] (d : α → ℝ) (hd : ∑ a, d a = 0) (S : α → Prop)
    [DecidablePred S] : |∑ a, if S a then d a else 0| ≤ (1 / 2) * ∑ a, |d a| := by
  have h1 : |∑ a, if S a then d a else 0| ≤ ∑ a, if S a then |d a| else 0 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun a _ => by split_ifs <;> simp))
  have h2 : |∑ a, if S a then 0 else d a| ≤ ∑ a, if S a then 0 else |d a| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun a _ => by split_ifs <;> simp))
  have h3 : (∑ a, if S a then d a else 0) + ∑ a, (if S a then 0 else d a) = 0 := by
    rw [← Finset.sum_add_distrib]
    have : ∑ a, ((if S a then d a else 0) + (if S a then 0 else d a)) = ∑ a, d a :=
      Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [this, hd]
  have h4 : (∑ a, if S a then |d a| else 0) + ∑ a, (if S a then 0 else |d a|) = ∑ a, |d a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have h5 : (∑ a, if S a then 0 else d a) = -∑ a, if S a then d a else 0 := by linarith
  rw [h5, abs_neg] at h2
  linarith

theorem lhl_sum {K X Y : Type*} [Fintype K] [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Nonempty X] (h : K → X → Y)
    (huniv : ∀ x x', x ≠ x' →
      ((univ.filter (fun k => h k x = h k x')).card : ℝ) * Fintype.card Y ≤ Fintype.card K) :
    ∑ p : K × Y, |((univ.filter (fun x => h p.1 x = p.2)).card : ℝ) /
        ((Fintype.card K : ℝ) * Fintype.card X) - 1 / ((Fintype.card K : ℝ) * Fintype.card Y)| ≤
      Real.sqrt ((Fintype.card Y : ℝ) / Fintype.card X) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · rw [Finset.univ_eq_empty, Finset.sum_empty]; exact Real.sqrt_nonneg _
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [Finset.univ_eq_empty, Finset.sum_empty]; exact Real.sqrt_nonneg _
  set a : ℝ := ((Fintype.card K : ℕ) : ℝ) with ha
  set b : ℝ := ((Fintype.card X : ℕ) : ℝ) with hb
  set c : ℝ := ((Fintype.card Y : ℕ) : ℝ) with hc
  have ha0 : 0 < a := by rw [ha]; exact_mod_cast Fintype.card_pos
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast Fintype.card_pos
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  set N : K × Y → ℝ := fun p => ((univ.filter (fun x => h p.1 x = p.2)).card : ℝ) with hN
  have hNsum : ∀ p : K × Y, N p = ∑ x, if h p.1 x = p.2 then (1 : ℝ) else 0 := by
    intro p; simp only [hN, Finset.card_filter]; push_cast; rfl
  -- first moment
  have hN1 : ∑ p : K × Y, N p = a * b := by
    rw [Fintype.sum_prod_type]
    have : ∀ k : K, ∑ y : Y, N (k, y) = b := by
      intro k
      simp_rw [hNsum]
      rw [Finset.sum_comm]
      simp [hb]
    simp [this, ha]
  -- second moment
  have hN2 : ∑ p : K × Y, N p ^ 2 ≤ a * b + b ^ 2 * a / c := by
    rw [Fintype.sum_prod_type]
    have hk : ∀ k : K, ∑ y : Y, N (k, y) ^ 2 =
        ∑ x, ∑ x', if h k x = h k x' then (1 : ℝ) else 0 := by
      intro k
      simp_rw [hNsum, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases hx : h k x = h k x'
      · simp [hx]
      · simp [hx, Ne.symm hx]
    simp_rw [hk]
    rw [Finset.sum_comm]
    have hswap : ∀ x : X, ∑ k : K, ∑ x' : X, (if h k x = h k x' then (1 : ℝ) else 0) =
        ∑ x' : X, ((univ.filter (fun k => h k x = h k x')).card : ℝ) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.card_filter]; push_cast; rfl
    simp_rw [hswap]
    have hC : ∀ x x' : X, ((univ.filter (fun k => h k x = h k x')).card : ℝ) ≤
        (if x = x' then a else 0) + a / c := by
      intro x x'
      by_cases hx : x = x'
      · rw [if_pos hx]
        have : ((univ.filter (fun k => h k x = h k x')).card : ℝ) ≤ a := by
          rw [ha]; exact_mod_cast Finset.card_le_univ _
        have : 0 ≤ a / c := by positivity
        linarith
      · rw [if_neg hx, zero_add, le_div_iff₀ hc0]
        exact huniv x x' hx
    calc ∑ x : X, ∑ x' : X, ((univ.filter (fun k => h k x = h k x')).card : ℝ)
        ≤ ∑ x : X, ∑ x' : X, ((if x = x' then a else 0) + a / c) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => hC x x'
      _ = a * b + b ^ 2 * a / c := by
          simp [Finset.sum_add_distrib, hb]
          ring
  -- Cauchy–Schwarz
  set d : K × Y → ℝ := fun p => N p / (a * b) - 1 / (a * c) with hd
  have hcard : ((univ : Finset (K × Y)).card : ℝ) = a * c := by
    simp [ha, hc]
  have hd2 : ∑ p, d p ^ 2 ≤ 1 / (a * b) := by
    have hexp : ∀ p, d p ^ 2 =
        N p ^ 2 / (a * b) ^ 2 - 2 / ((a * b) * (a * c)) * N p + 1 / (a * c) ^ 2 := by
      intro p; simp only [hd]; field_simp; ring
    have hsum : ∑ p, d p ^ 2 = (∑ p, N p ^ 2) / (a * b) ^ 2 -
        2 / ((a * b) * (a * c)) * (∑ p, N p) + (a * c) * (1 / (a * c) ^ 2) := by
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hsum, hN1]
    have h1 : (∑ p, N p ^ 2) / (a * b) ^ 2 ≤ (a * b + b ^ 2 * a / c) / (a * b) ^ 2 :=
      div_le_div_of_nonneg_right hN2 (by positivity)
    have h2 : (a * b + b ^ 2 * a / c) / (a * b) ^ 2 - 2 / ((a * b) * (a * c)) * (a * b) +
        (a * c) * (1 / (a * c) ^ 2) = 1 / (a * b) := by
      field_simp; ring
    linarith
  have hcs : (∑ p, |d p|) ^ 2 ≤ (a * c) * ∑ p, |d p| ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (K × Y))) (f := fun p => |d p|)
    rwa [hcard] at this
  simp_rw [sq_abs] at hcs
  have hfin : (∑ p, |d p|) ^ 2 ≤ c / b := by
    calc (∑ p, |d p|) ^ 2 ≤ (a * c) * ∑ p, d p ^ 2 := hcs
      _ ≤ (a * c) * (1 / (a * b)) := by gcongr
      _ = c / b := by field_simp
  calc ∑ p, |d p| = Real.sqrt ((∑ p, |d p|) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun p _ => abs_nonneg _)).symm
    _ ≤ Real.sqrt (c / b) := Real.sqrt_le_sqrt hfin

end LHLCore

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

namespace CitySISSol
open CitySIS
open Classical Matrix

section
set_option linter.unusedSectionVars false
variable {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If `d` has a coordinate squaring to `1`, then `A ↦ A d` has fibres of size `|Mat| / q^n`. -/
lemma card_mulVec_fiber (d : ι → ZMod q) (j : ι) (hj : d j * d j = 1) (t : Fin n → ZMod q) :
    (Finset.univ.filter (fun A : Mat q n ι => A *ᵥ d = t)).card *
      Fintype.card (Fin n → ZMod q) = Fintype.card (Mat q n ι) := by
  apply LHLCore.card_fiber_mul (fun A : Mat q n ι => A *ᵥ d)
  intro t
  refine ⟨Equiv.addRight (Matrix.of fun i j' => if j' = j then d j * t i else 0), fun A => ?_⟩
  simp only [Equiv.coe_addRight, Matrix.add_mulVec]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [mul_comm (d j), mul_assoc, hj, mul_one]

lemma bvec_sub_unit {x y : ι → Bool} (h : x ≠ y) :
    ∃ j, ((bvec x - bvec y : ι → ZMod q) j) * ((bvec x - bvec y : ι → ZMod q) j) = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  refine ⟨j, ?_⟩
  simp only [Pi.sub_apply, bvec]
  cases hx : x j <;> cases hy : y j <;> simp_all

lemma ajtai_universal (x y : ι → Bool) (h : x ≠ y) :
    ((Finset.univ.filter (fun A : Mat q n ι => ajtai A x = ajtai A y)).card : ℝ) *
      Fintype.card (Fin n → ZMod q) ≤ Fintype.card (Mat q n ι) := by
  obtain ⟨j, hj⟩ := bvec_sub_unit (q := q) h
  have := card_mulVec_fiber (n := n) (bvec x - bvec y : ι → ZMod q) j hj 0
  have hset : (Finset.univ.filter (fun A : Mat q n ι => ajtai A x = ajtai A y)) =
      (Finset.univ.filter (fun A : Mat q n ι => A *ᵥ (bvec x - bvec y) = 0)) := by
    refine Finset.filter_congr fun A _ => ?_
    rw [ajtai, ajtai, Matrix.mulVec_sub, sub_eq_zero]
  rw [hset]
  exact_mod_cast this.le

theorem ajtai_regular :
    sd (fun w : Mat q n ι × (ι → Bool) => (w.1, ajtai w.1 w.2))
        (fun w : Mat q n ι × (Fin n → ZMod q) => w) ≤
      (1 / 2) * Real.sqrt ((q : ℝ) ^ n / 2 ^ Fintype.card ι) := by
  unfold sd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have key := LHLCore.lhl_sum (K := Mat q n ι) (X := ι → Bool) (Y := Fin n → ZMod q)
    (fun A x => ajtai A x) ajtai_universal
  have hR : ((Fintype.card (Fin n → ZMod q) : ℕ) : ℝ) / ((Fintype.card (ι → Bool) : ℕ) : ℝ) =
      (q : ℝ) ^ n / 2 ^ Fintype.card ι := by
    simp [ZMod.card]
  rw [hR] at key
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  · rw [prob_eq, Fintype.card_prod]
    push_cast
    congr 2
    refine Finset.card_bij' (fun w _ => w.2) (fun x _ => (p.1, x)) ?_ ?_ ?_ ?_
    · rintro ⟨A, x⟩ hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have h1 := congrArg Prod.fst hw
      have h2 := congrArg Prod.snd hw
      simp only at h1 h2
      rw [← h1]; exact h2
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hx]
    · rintro ⟨A, x⟩ hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have h1 := congrArg Prod.fst hw
      simp only at h1
      simp [h1]
    · intro x hx; rfl
  · rw [prob_eq, Fintype.card_prod]
    push_cast
    congr 1
    simp [Finset.filter_eq']

end

end CitySISSol

namespace CitySISSol
open CitySIS
open Classical Matrix

section SD
variable {Ω Ω' α : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α]

lemma prob_map_eq_sum (X : Ω → α) (S : α → Prop) :
    prob (fun ω => S (X ω)) = ∑ a, if S a then prob (fun ω => X ω = a) else 0 := by
  rw [prob_eq_sum]
  simp_rw [prob_eq_sum]
  have h : ∀ a, (if S a then (∑ ω, if X ω = a then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) else 0) =
      (∑ ω, if X ω = a then (if S a then (1 : ℝ) else 0) else 0) / (Fintype.card Ω : ℝ) := by
    intro a; split_ifs <;> simp
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [Finset.sum_ite_eq]

lemma sum_prob_eq_one [Nonempty Ω] (X : Ω → α) : ∑ a, prob (fun ω => X ω = a) = 1 := by
  have h := prob_map_eq_sum X (fun _ => True)
  simp only [if_true] at h
  rw [← h, prob_eq]
  simp

lemma sd_nonneg (X : Ω → α) (Y : Ω' → α) : 0 ≤ sd X Y := by
  unfold sd
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => abs_nonneg _)

lemma sd_event [Nonempty Ω] [Nonempty Ω'] (X : Ω → α) (Y : Ω' → α) (S : α → Prop) :
    |prob (fun ω => S (X ω)) - prob (fun ω => S (Y ω))| ≤ sd X Y := by
  rw [prob_map_eq_sum X S, prob_map_eq_sum Y S, ← Finset.sum_sub_distrib]
  have h : ∀ a, ((if S a then prob (fun ω => X ω = a) else 0) -
      (if S a then prob (fun ω => Y ω = a) else 0)) =
      if S a then (prob (fun ω => X ω = a) - prob (fun ω => Y ω = a)) else 0 := by
    intro a; split_ifs <;> simp
  simp_rw [h]
  unfold sd
  apply LHLCore.tv_event (fun a => prob (fun ω => X ω = a) - prob (fun ω => Y ω = a))
  rw [Finset.sum_sub_distrib, sum_prob_eq_one, sum_prob_eq_one, sub_self]

lemma sd_event_coin [Nonempty Ω] [Nonempty Ω'] (X : Ω → α) (Y : Ω' → α)
    {W : Type*} [Fintype W] (P : W → α → Prop) :
    |prob (fun w : W × Ω => P w.1 (X w.2)) - prob (fun w : W × Ω' => P w.1 (Y w.2))| ≤
      sd X Y := by
  rw [prob_prod, prob_prod, ← sub_div, ← Finset.sum_sub_distrib, abs_div]
  rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | h0
  · simp [h0, sd_nonneg]
  · have hpos : (0 : ℝ) < Fintype.card W := by exact_mod_cast h0
    rw [abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∑ w : W, (prob (fun r => P w (X r)) - prob (fun r => P w (Y r)))|
        ≤ ∑ w : W, |prob (fun r => P w (X r)) - prob (fun r => P w (Y r))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : W, sd X Y := Finset.sum_le_sum fun w _ => sd_event X Y (P w)
      _ = sd X Y * Fintype.card W := by simp [mul_comm]

end SD

theorem isis_le_sis {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : ℕ) (B : ISISAdv q n ι) :
    advISIS β B ≤ advSIS (β + 1) (isisRed B) +
      (1 / 2) * Real.sqrt ((q : ℝ) ^ n / 2 ^ Fintype.card ι) +
      (q : ℝ) ^ n / 2 ^ Fintype.card ι := by
  have hdp := sd_event_coin (fun w : Mat q n ι × (ι → Bool) => (w.1, ajtai w.1 w.2))
    (fun w : Mat q n ι × (Fin n → ZMod q) => w) (W := B.Ω)
    (fun ω a => IsISIS β a.1 a.2 (B.run ω a.1 a.2))
  have hreg := ajtai_regular (q := q) (n := n) (ι := ι)
  have hI : advISIS β B = prob (fun w : B.Ω × (Mat q n ι × (Fin n → ZMod q)) =>
      IsISIS β w.2.1 w.2.2 (B.run w.1 w.2.1 w.2.2)) := rfl
  let e : B.Ω × Mat q n ι × (ι → Bool) ≃ (B.Ω × (ι → Bool)) × Mat q n ι :=
    ⟨fun w => ((w.1, w.2.2), w.2.1), fun w => (w.1.1, w.2, w.1.2), fun _ => rfl, fun _ => rfl⟩
  have hS : advSIS (β + 1) (isisRed B) = prob (fun w : B.Ω × Mat q n ι × (ι → Bool) =>
      IsSIS (β + 1) w.2.1 (bint w.2.2 - B.run w.1 w.2.1 (ajtai w.2.1 w.2.2))) :=
    (prob_equiv e (fun w : (B.Ω × (ι → Bool)) × Mat q n ι =>
      IsSIS (β + 1) w.2 ((isisRed B).run w.1 w.2))).symm
  have hG : prob (fun w : B.Ω × (Mat q n ι × (ι → Bool)) =>
      IsISIS β w.2.1 (ajtai w.2.1 w.2.2) (B.run w.1 w.2.1 (ajtai w.2.1 w.2.2))) ≤
      advSIS (β + 1) (isisRed B) + (q : ℝ) ^ n / 2 ^ Fintype.card ι := by
    rw [hS]
    refine (prob_union_le
      (F := fun w : B.Ω × Mat q n ι × (ι → Bool) =>
        IsSIS (β + 1) w.2.1 (bint w.2.2 - B.run w.1 w.2.1 (ajtai w.2.1 w.2.2)))
      (G := fun w : B.Ω × Mat q n ι × (ι → Bool) =>
        bint w.2.2 = B.run w.1 w.2.1 (ajtai w.2.1 w.2.2)) (fun w h => ?_)).trans ?_
    · by_cases hx : bint w.2.2 = B.run w.1 w.2.1 (ajtai w.2.1 w.2.2)
      · exact Or.inr hx
      · refine Or.inl ⟨sub_ne_zero.2 hx, fun j => ?_, ?_⟩
        · have h1 := h.1 j
          have h2 := abs_bint_le w.2.2 j
          have h3 := abs_sub (bint w.2.2 j) (B.run w.1 w.2.1 (ajtai w.2.1 w.2.2) j)
          simp only [Pi.sub_apply]
          push_cast
          linarith
        · rw [zvec_sub, zvec_bint, Matrix.mulVec_sub, h.2]
          exact sub_self _
    · refine add_le_add le_rfl ((prob_le_of_injOn
        (fun w : B.Ω × Mat q n ι × (ι → Bool) => (w.1, w.2.1, ajtai w.2.1 w.2.2)) ?_).trans
        (card_ratio_le _ _))
      rintro ⟨ω, A, x⟩ ⟨ω', A', x'⟩ ha hb hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl, h3⟩ := hab
      simp only at ha hb
      have : bint x = bint x' := by rw [ha, hb, h3]
      rw [bint_injective this]
  rw [hI]
  have := abs_le.1 hdp
  linarith [this.1]

end CitySISSol

namespace CitySISSol
open CitySIS
open Classical Matrix

section
set_option linter.unusedSectionVars false
variable {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma prob_eq' {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [prob_eq]; congr

lemma prob_eq_zero {Ω : Type*} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬E ω) : prob E = 0 := by
  rw [prob_congr (F := fun _ => False) (fun ω => iff_false_intro (h ω)), prob_eq]
  simp

lemma natAbs_valMinAbs_intCast_le (t : ℤ) : ((t : ZMod q)).valMinAbs.natAbs ≤ t.natAbs :=
  ZMod.natAbs_min_of_le_div_two q _ t (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- In the real LWE world the inner product with an SIS solution is small. -/
lemma real_small {E : Type} (χ : E → ZMod q) (β B : ℕ)
    (hχ : ∀ e, (χ e).valMinAbs.natAbs ≤ B) (A : Mat q n ι) (z : ι → ℤ) (hz : IsSIS β A z)
    (s : Fin n → ZMod q) (ε : ι → E) :
    (zvec z ⬝ᵥ (s ᵥ* A + fun j => χ (ε j))).valMinAbs.natAbs ≤ Fintype.card ι * β * B := by
  have h1 : (zvec z : ι → ZMod q) ⬝ᵥ (s ᵥ* A) = 0 := by
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, hz.2.2, dotProduct_zero]
  have h2 : (zvec z : ι → ZMod q) ⬝ᵥ (fun j => χ (ε j)) =
      ((∑ j, z j * (χ (ε j)).valMinAbs : ℤ) : ZMod q) := by
    simp only [dotProduct, zvec]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  rw [dotProduct_add, h1, zero_add, h2]
  refine (natAbs_valMinAbs_intCast_le _).trans ?_
  have h3 : |∑ j, z j * (χ (ε j)).valMinAbs| ≤ ((Fintype.card ι * β * B : ℕ) : ℤ) := by
    calc |∑ j, z j * (χ (ε j)).valMinAbs| ≤ ∑ j, |z j * (χ (ε j)).valMinAbs| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, ((β : ℤ) * B) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hb : |(χ (ε j)).valMinAbs| ≤ (B : ℤ) := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast hχ (ε j)
          exact mul_le_mul (hz.2.1 j) hb (abs_nonneg _) (by positivity)
      _ = ((Fintype.card ι * β * B : ℕ) : ℤ) := by
          simp [mul_assoc]
  rw [Int.abs_eq_natAbs] at h3
  exact_mod_cast h3

lemma card_small_le (T : ℕ) :
    (Finset.univ.filter (fun a : ZMod q => a.valMinAbs.natAbs ≤ T)).card ≤ 2 * T + 1 := by
  have h : (Finset.univ.filter (fun a : ZMod q => a.valMinAbs.natAbs ≤ T)).card ≤
      (Finset.Icc (-(T : ℤ)) T).card := by
    apply Finset.card_le_card_of_injOn (fun a => a.valMinAbs)
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    · intro a _ b _ hab
      exact ZMod.valMinAbs_inj.1 hab
  refine h.trans (le_of_eq ?_)
  rw [Int.card_Icc]
  omega

/-- For `c` with a nonzero coordinate modulo a prime, `⟨c, b⟩` is uniform. -/
lemma unif_small [Fact q.Prime] (c : ι → ZMod q) (j : ι) (hj : c j ≠ 0) (T : ℕ) :
    prob (fun b : ι → ZMod q => (c ⬝ᵥ b).valMinAbs.natAbs ≤ T) ≤ (2 * (T : ℝ) + 1) / q := by
  have hfib : ∀ a : ZMod q, prob (fun b : ι → ZMod q => c ⬝ᵥ b = a) = 1 / (q : ℝ) := by
    intro a
    have := LHLCore.card_fiber_mul (fun b : ι → ZMod q => c ⬝ᵥ b)
      (fun t => ⟨Equiv.addRight (Pi.single j ((c j)⁻¹ * t)), fun b => by
        simp only [Equiv.coe_addRight, dotProduct_add, dotProduct_single]
        rw [mul_inv_cancel_left₀ hj]⟩) a
    rw [ZMod.card] at this
    rw [prob_eq', ← this]
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    push_cast
    by_cases h0 : ((Finset.univ.filter (fun b : ι → ZMod q => c ⬝ᵥ b = a)).card : ℝ) = 0
    · exfalso
      have h1 : (Fintype.card (ι → ZMod q) : ℝ) = 0 := by rw [← this]; push_cast; rw [h0, zero_mul]
      exact (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (ι → ZMod q) : ℝ) ≠ 0) h1
    · rw [← div_div, div_self h0]
  rw [prob_map_eq_sum (fun b : ι → ZMod q => c ⬝ᵥ b) (fun a => a.valMinAbs.natAbs ≤ T)]
  simp_rw [hfib]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_small_le (q := q) T

lemma zvec_ne_zero [Fact q.Prime] (β : ℕ) (hβ : β < q) (A : Mat q n ι) (z : ι → ℤ)
    (hz : IsSIS β A z) : ∃ j, (zvec z : ι → ZMod q) j ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz.1
  refine ⟨j, fun h0 => hj ?_⟩
  simp only [zvec] at h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact Int.eq_zero_of_abs_lt_dvd h0 (lt_of_le_of_lt (hz.2.1 j) (by exact_mod_cast hβ))

theorem sis_le_lwe [Fact q.Prime]
    {E : Type} [Fintype E] [Nonempty E] (χ : E → ZMod q) (β B : ℕ) (hβ : β < q)
    (hχ : ∀ e, (χ e).valMinAbs.natAbs ≤ B) (S : SISAdv q n ι) :
    advSIS β S ≤ advLWE χ (lweRed β (Fintype.card ι * β * B) S) +
      (2 * ((Fintype.card ι * β * B : ℕ) : ℝ) + 1) / q := by
  set T := Fintype.card ι * β * B with hT
  -- real world
  have hreal : prob (fun w : S.Ω × Mat q n ι × (Fin n → ZMod q) × (ι → E) =>
      (lweRed β T S).run w.1 w.2.1 (w.2.2.1 ᵥ* w.2.1 + fun j => χ (w.2.2.2 j)) = true) =
      advSIS β S := by
    have h1 : prob (fun w : S.Ω × Mat q n ι × (Fin n → ZMod q) × (ι → E) =>
        (lweRed β T S).run w.1 w.2.1 (w.2.2.1 ᵥ* w.2.1 + fun j => χ (w.2.2.2 j)) = true) =
        prob (fun w : S.Ω × Mat q n ι × (Fin n → ZMod q) × (ι → E) =>
          IsSIS β w.2.1 (S.run w.1 w.2.1)) := by
      refine prob_congr fun w => ?_
      simp only [lweRed, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, real_small χ β B hχ _ _ h _ _⟩⟩
    rw [h1]
    have h2 := prob_equiv (Equiv.prodAssoc S.Ω (Mat q n ι) ((Fin n → ZMod q) × (ι → E)))
      (fun w : S.Ω × Mat q n ι × (Fin n → ZMod q) × (ι → E) => IsSIS β w.2.1 (S.run w.1 w.2.1))
    rw [← h2]
    exact prob_fst (R := (Fin n → ZMod q) × (ι → E))
      (fun w : S.Ω × Mat q n ι => IsSIS β w.2 (S.run w.1 w.2))
  -- uniform world
  have hunif : prob (fun w : S.Ω × Mat q n ι × (ι → ZMod q) =>
      (lweRed β T S).run w.1 w.2.1 w.2.2 = true) ≤ (2 * (T : ℝ) + 1) / q := by
    have h2 := prob_equiv (Equiv.prodAssoc S.Ω (Mat q n ι) (ι → ZMod q))
      (fun w : S.Ω × Mat q n ι × (ι → ZMod q) => (lweRed β T S).run w.1 w.2.1 w.2.2 = true)
    rw [← h2]
    apply prob_prod_le _ _ (by positivity)
    rintro ⟨ω, A⟩
    by_cases hz : IsSIS β A (S.run ω A)
    · obtain ⟨j, hj⟩ := zvec_ne_zero β hβ A _ hz
      refine le_trans (prob_mono fun b hb => ?_) (unif_small (zvec (S.run ω A)) j hj T)
      simp only [lweRed, Equiv.prodAssoc_apply, decide_eq_true_eq] at hb
      exact hb.2
    · refine le_trans (le_of_eq (prob_eq_zero fun b hb => ?_))
        (by positivity : (0 : ℝ) ≤ (2 * (T : ℝ) + 1) / q)
      simp only [lweRed, Equiv.prodAssoc_apply, decide_eq_true_eq] at hb
      exact hz hb.1
  have hle : prob (fun w : S.Ω × Mat q n ι × (Fin n → ZMod q) × (ι → E) =>
      (lweRed β T S).run w.1 w.2.1 (w.2.2.1 ᵥ* w.2.1 + fun j => χ (w.2.2.2 j)) = true) -
      prob (fun w : S.Ω × Mat q n ι × (ι → ZMod q) =>
        (lweRed β T S).run w.1 w.2.1 w.2.2 = true) ≤ advLWE χ (lweRed β T S) :=
    le_abs_self _
  linarith

end

end CitySISSol

open CitySIS in
theorem solution {q n : ℕ} [NeZero q] [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type} [Fintype E] [Nonempty E] (χ : E → ZMod q) (β B : ℕ) (hβ : β < q)
    (hχ : ∀ e, (χ e).valMinAbs.natAbs ≤ B) (S : SISAdv q n ι) :
    advSIS β S ≤ advLWE χ (lweRed β (Fintype.card ι * β * B) S) +
      (2 * ((Fintype.card ι * β * B : ℕ) : ℝ) + 1) / q :=
  CitySISSol.sis_le_lwe χ β B hβ hχ S
