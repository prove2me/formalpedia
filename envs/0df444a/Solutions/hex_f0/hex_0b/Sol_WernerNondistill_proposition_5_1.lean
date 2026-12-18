-- Prove2me | solution 1 for WernerNondistill.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:24:58.358168+00:00
-- url     : https://prove2.me/submissions/a6b9a900-738c-4ac5-8cea-8bde720596d1

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_33.hex_9c.Def_WernerNondistill_QubitMarginal
import Definitions.hex_c2.hex_fe.Def_WernerNondistill_DoubleSkew
import Theorems.hex_ff.hex_c6.Thm_WernerNondistill_theorem_4_2

open Matrix
open scoped ComplexOrder

namespace P51aux

open WernerNondistill

/-! ### Skew matrix units -/

section skew

variable {W : Type} [Fintype W] [DecidableEq W]

/-- `L_ij = |i⟩⟨j| − |j⟩⟨i|`. -/
def Lm (i j : W) : Matrix W W ℂ :=
  Matrix.of fun a a' => (if a = i ∧ a' = j then 1 else 0) - (if a = j ∧ a' = i then 1 else 0)

lemma Lm_skew (i j : W) : (Lm i j)ᵀ = -Lm i j := by
  ext a b
  simp only [Lm, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  have e1 : (if b = i ∧ a = j then (1 : ℂ) else 0) = if a = j ∧ b = i then 1 else 0 :=
    if_congr and_comm rfl rfl
  have e2 : (if b = j ∧ a = i then (1 : ℂ) else 0) = if a = i ∧ b = j then 1 else 0 :=
    if_congr and_comm rfl rfl
  rw [e1, e2]; ring

lemma Lm_real (i j a a' : W) : star (Lm i j a a') = Lm i j a a' := by
  simp only [Lm, Matrix.of_apply]
  split_ifs <;> simp

lemma sum_ind (x y : W) (f : W → W → ℂ) :
    ∑ i, ∑ j, (if x = i ∧ y = j then (1 : ℂ) else 0) * f i j = f x y := by
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `∑_{i,j} L_ij(a,a') L_ij(c,c') = 2([a=c][a'=c'] − [a=c'][a'=c])`. -/
lemma Lm_contr (a a' c c' : W) :
    ∑ i, ∑ j, Lm i j a a' * Lm i j c c' =
      2 * ((if a = c ∧ a' = c' then 1 else 0) - (if a = c' ∧ a' = c then 1 else 0)) := by
  set g : W → W → ℂ := fun i j => (if c = i ∧ c' = j then 1 else 0) - (if c = j ∧ c' = i then 1 else 0)
    with hg
  have hB : ∀ i j : W, (if a = j ∧ a' = i then (1 : ℂ) else 0) = if a' = i ∧ a = j then 1 else 0 :=
    fun i j => if_congr and_comm rfl rfl
  have e : ∀ i j, Lm i j a a' * Lm i j c c' =
      (if a = i ∧ a' = j then (1 : ℂ) else 0) * g i j - (if a' = i ∧ a = j then (1 : ℂ) else 0) * g i j := by
    intro i j
    simp only [Lm, Matrix.of_apply, hg, hB]
    ring
  simp only [e, Finset.sum_sub_distrib, sum_ind]
  simp only [hg]
  have q1 : (if c = a' ∧ c' = a then (1 : ℂ) else 0) = if a = c' ∧ a' = c then 1 else 0 := by
    by_cases h : c = a' ∧ c' = a
    · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩)]
  have q2 : (if c = a ∧ c' = a' then (1 : ℂ) else 0) = if a = c ∧ a' = c' then 1 else 0 := by
    by_cases h : c = a ∧ c' = a'
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
  rw [q1, q2]; ring

end skew

section main

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- `W_{ijkl} = L_ij ⊗ M_kl`. -/
def Wm (i j : U) (k l : V) : Matrix (U × V) (U × V) ℂ :=
  Matrix.kroneckerMap (· * ·) (Lm i j) (Lm k l)

lemma Wm_alt (i j : U) (k l : V) : Wm i j k l ∈ altTensor U V :=
  Submodule.subset_span ⟨Lm i j, Lm k l, Lm_skew i j, Lm_skew k l, rfl⟩

lemma Wm_real (i j : U) (k l : V) (x y : U × V) : star (Wm i j k l x y) = Wm i j k l x y := by
  simp only [Wm, Matrix.kroneckerMap_apply, star_mul', Lm_real]

lemma Wm_contr (x x' y y' : U × V) :
    ∑ i, ∑ j, ∑ k, ∑ l, Wm i j k l x x' * Wm i j k l y y' =
      4 * (((if x.1 = y.1 ∧ x'.1 = y'.1 then 1 else 0) - (if x.1 = y'.1 ∧ x'.1 = y.1 then 1 else 0)) *
        ((if x.2 = y.2 ∧ x'.2 = y'.2 then 1 else 0) - (if x.2 = y'.2 ∧ x'.2 = y.2 then 1 else 0))) := by
  have e : ∀ i j k l, Wm i j k l x x' * Wm i j k l y y' =
      (Lm i j x.1 x'.1 * Lm i j y.1 y'.1) * (Lm k l x.2 x'.2 * Lm k l y.2 y'.2) := by
    intro i j k l; simp only [Wm, Matrix.kroneckerMap_apply]; ring
  simp only [e]
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, (Lm i j x.1 x'.1 * Lm i j y.1 y'.1) *
      (Lm k l x.2 x'.2 * Lm k l y.2 y'.2) =
      (∑ i, ∑ j, Lm i j x.1 x'.1 * Lm i j y.1 y'.1) * (∑ k, ∑ l, Lm k l x.2 x'.2 * Lm k l y.2 y'.2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [h2, Lm_contr, Lm_contr]; ring

lemma sum_pt (p q : U × V) (f : U × V → U × V → ℂ) (P : U × V → U × V → Prop)
    [∀ y y', Decidable (P y y')] (hP : ∀ y y', P y y' ↔ (y = p ∧ y' = q)) :
    ∑ y, ∑ y', f y y' * (if P y y' then 1 else 0) = f p q := by
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [if_pos ((hP p q).mpr ⟨rfl, rfl⟩), mul_one]
    · intro y' _ hy'; rw [if_neg (fun h => hy' ((hP p y').mp h).2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun y' _ => ?_
    rw [if_neg (fun h => hy ((hP y y').mp h).1), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma eval4 (f : U × V → U × V → ℂ) (x x' : U × V) :
    ∑ y, ∑ y', f y y' *
      (((if x.1 = y.1 ∧ x'.1 = y'.1 then 1 else 0) - (if x.1 = y'.1 ∧ x'.1 = y.1 then 1 else 0)) *
        ((if x.2 = y.2 ∧ x'.2 = y'.2 then 1 else 0) - (if x.2 = y'.2 ∧ x'.2 = y.2 then 1 else 0))) =
      f x x' - f (x.1, x'.2) (x'.1, x.2) - f (x'.1, x.2) (x.1, x'.2) + f x' x := by
  have e : ∀ y y' : U × V,
      f y y' * (((if x.1 = y.1 ∧ x'.1 = y'.1 then (1 : ℂ) else 0) -
        (if x.1 = y'.1 ∧ x'.1 = y.1 then 1 else 0)) *
        ((if x.2 = y.2 ∧ x'.2 = y'.2 then 1 else 0) - (if x.2 = y'.2 ∧ x'.2 = y.2 then 1 else 0))) =
      f y y' * (if (x.1 = y.1 ∧ x'.1 = y'.1) ∧ (x.2 = y.2 ∧ x'.2 = y'.2) then 1 else 0) -
      f y y' * (if (x.1 = y.1 ∧ x'.1 = y'.1) ∧ (x.2 = y'.2 ∧ x'.2 = y.2) then 1 else 0) -
      f y y' * (if (x.1 = y'.1 ∧ x'.1 = y.1) ∧ (x.2 = y.2 ∧ x'.2 = y'.2) then 1 else 0) +
      f y y' * (if (x.1 = y'.1 ∧ x'.1 = y.1) ∧ (x.2 = y'.2 ∧ x'.2 = y.2) then 1 else 0) := by
    intro y y'
    simp only [ite_and]
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_pt x x' f _ (fun y y' => by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨Prod.ext h1.symm h3.symm, Prod.ext h2.symm h4.symm⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩)]
  rw [sum_pt (x.1, x'.2) (x'.1, x.2) f _ (fun y y' => by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨Prod.ext h1.symm h4.symm, Prod.ext h2.symm h3.symm⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩)]
  rw [sum_pt (x'.1, x.2) (x.1, x'.2) f _ (fun y y' => by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨Prod.ext h2.symm h3.symm, Prod.ext h1.symm h4.symm⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩)]
  rw [sum_pt x' x f _ (fun y y' => by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨Prod.ext h2.symm h4.symm, Prod.ext h1.symm h3.symm⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩)]

variable (e d : Fin 2 → U × V → ℂ)

/-- `β_{st}(W) = e_sᵀ W d_t`. -/
def beta (W : Matrix (U × V) (U × V) ℂ) (s t : Fin 2) : ℂ := ∑ y, e s y * (W *ᵥ d t) y

lemma comm4 {A X1 X2 X3 X4 : Type} [Fintype A] [Fintype X1] [Fintype X2] [Fintype X3]
    [Fintype X4] (g : A → X1 → X2 → X3 → X4 → ℂ) :
    ∑ a, ∑ x1, ∑ x2, ∑ x3, ∑ x4, g a x1 x2 x3 x4 = ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ a, g a x1 x2 x3 x4 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x3 _ => ?_
  rw [Finset.sum_comm]

/-- Step A: contraction of the Kraus sum. -/
lemma stepA (s t : Fin 2) :
    ∑ i, ∑ j, ∑ k, ∑ l, star (beta e d (Wm i j k l) t s) * beta e d (Wm i j k l) s t =
      4 * ∑ x, ∑ x',
        (star (e t x) * star (d s x') * e s x * d t x' -
          star (e t x) * star (d s x') * e s (x.1, x'.2) * d t (x'.1, x.2) -
          star (e t x) * star (d s x') * e s (x'.1, x.2) * d t (x.1, x'.2) +
          star (e t x) * star (d s x') * e s x' * d t x) := by
  have hprod : ∀ (W : Matrix (U × V) (U × V) ℂ), (∀ x y, star (W x y) = W x y) →
      star (beta e d W t s) * beta e d W s t =
        ∑ x, ∑ x', ∑ y, ∑ y', (star (e t x) * star (d s x') * e s y * d t y') * (W x x' * W y y') := by
    intro W hW
    have h1 : star (beta e d W t s) = ∑ x, ∑ x', star (e t x) * W x x' * star (d s x') := by
      simp only [beta, Matrix.mulVec, dotProduct, star_sum, star_mul', hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      ring
    have h2 : beta e d W s t = ∑ y, ∑ y', e s y * W y y' * d t y' := by
      simp only [beta, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      ring
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    ring
  simp only [fun i j k l => hprod (Wm i j k l) (Wm_real i j k l)]
  set F : U × V → U × V → U × V → U × V → ℂ := fun x x' y y' =>
    star (e t x) * star (d s x') * e s y * d t y' with hF
  have hmove : ∑ i, ∑ j, ∑ k, ∑ l, ∑ x, ∑ x', ∑ y, ∑ y', F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') =
      ∑ x, ∑ x', ∑ y, ∑ y', ∑ i, ∑ j, ∑ k, ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') := by
    have s1 : ∀ i j k, ∑ l, ∑ x, ∑ x', ∑ y, ∑ y', F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') =
        ∑ x, ∑ x', ∑ y, ∑ y', ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') :=
      fun i j k => comm4 _
    simp only [s1]
    have s2 : ∀ i j, ∑ k, ∑ x, ∑ x', ∑ y, ∑ y', ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') =
        ∑ x, ∑ x', ∑ y, ∑ y', ∑ k, ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') :=
      fun i j => comm4 (fun k x x' y y' => ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y'))
    simp only [s2]
    have s3 : ∀ i, ∑ j, ∑ x, ∑ x', ∑ y, ∑ y', ∑ k, ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') =
        ∑ x, ∑ x', ∑ y, ∑ y', ∑ j, ∑ k, ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') :=
      fun i => comm4 (fun j x x' y y' => ∑ k, ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y'))
    simp only [s3]
    exact comm4 (fun i x x' y y' => ∑ j, ∑ k, ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y'))
  rw [hmove]
  have hW : ∀ x x' y y', ∑ i, ∑ j, ∑ k, ∑ l, F x x' y y' * (Wm i j k l x x' * Wm i j k l y y') =
      4 * (F x x' y y' * (((if x.1 = y.1 ∧ x'.1 = y'.1 then 1 else 0) -
        (if x.1 = y'.1 ∧ x'.1 = y.1 then 1 else 0)) *
        ((if x.2 = y.2 ∧ x'.2 = y'.2 then 1 else 0) - (if x.2 = y'.2 ∧ x'.2 = y.2 then 1 else 0)))) := by
    intro x x' y y'
    rw [mul_left_comm, ← Wm_contr x x' y y']
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => hW x x' y y']
  simp only [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  exact eval4 (fun y y' => F x x' y y') x x'

/-- Step B: the four contracted sums. -/
lemma stepB (he : ∀ r s : Fin 2, ∑ x, star (e r x) * e s x = if r = s then 1 else 0) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, ∑ t, star (beta e d (Wm i j k l) t s) * beta e d (Wm i j k l) s t =
      4 * ((∑ s, ∑ x, star (d s x) * d s x) -
        (∑ s, ∑ t, ∑ x, ∑ x', star (e t x) * star (d s x') * e s (x.1, x'.2) * d t (x'.1, x.2)) -
        (∑ s, ∑ t, ∑ x, ∑ x', star (e t x) * star (d s x') * e s (x'.1, x.2) * d t (x.1, x'.2)) +
        (∑ s, ∑ x, star (e s x) * d s x) * star (∑ s, ∑ x, star (e s x) * d s x)) := by
  have hmove : ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, ∑ t, star (beta e d (Wm i j k l) t s) * beta e d (Wm i j k l) s t =
      ∑ s, ∑ t, ∑ i, ∑ j, ∑ k, ∑ l, star (beta e d (Wm i j k l) t s) * beta e d (Wm i j k l) s t := by
    have h1 : ∀ i j k l, ∑ s, ∑ t, star (beta e d (Wm i j k l) t s) * beta e d (Wm i j k l) s t =
        ∑ q : Fin 2 × Fin 2, star (beta e d (Wm i j k l) q.2 q.1) * beta e d (Wm i j k l) q.1 q.2 :=
      fun i j k l => (Fintype.sum_prod_type' (fun s t => star (beta e d (Wm i j k l) t s) *
        beta e d (Wm i j k l) s t)).symm
    simp only [h1]
    rw [← comm4 (fun (q : Fin 2 × Fin 2) i j k l => star (beta e d (Wm i j k l) q.2 q.1) *
      beta e d (Wm i j k l) q.1 q.2)]
    exact Fintype.sum_prod_type' (fun s t => ∑ i, ∑ j, ∑ k, ∑ l, star (beta e d (Wm i j k l) t s) *
      beta e d (Wm i j k l) s t)
  rw [hmove]
  simp only [stepA]
  simp only [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ s, ∑ t, ∑ x, ∑ x', star (e t x) * star (d s x') * e s x * d t x' =
      ∑ s, ∑ x, star (d s x) * d s x := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have : ∀ t, ∑ x, ∑ x', star (e t x) * star (d s x') * e s x * d t x' =
        (∑ x, star (e t x) * e s x) * (∑ x', star (d s x') * d t x') := by
      intro t
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      ring
    simp only [this, he]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  have t4 : ∑ s, ∑ t, ∑ x, ∑ x', star (e t x) * star (d s x') * e s x' * d t x =
      (∑ s, ∑ x, star (e s x) * d s x) * star (∑ s, ∑ x, star (e s x) * d s x) := by
    have hA : ∀ s t, ∑ x, ∑ x', star (e t x) * star (d s x') * e s x' * d t x =
        (∑ x, star (e t x) * d t x) * star (∑ x, star (e s x) * d s x) := by
      intro s t
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      rw [star_mul', star_star]
      ring
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hA s t]
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_comm]
  rw [t1, t4]

lemma UQ_compact (s t : Fin 2) :
    ∑ x, ∑ x', star (e t x) * star (d s x') * e s (x'.1, x.2) * d t (x.1, x'.2) =
      ∑ u, ∑ u', (∑ v, star (d s (u, v)) * d t (u', v)) * (∑ w, e s (u, w) * star (e t (u', w))) := by
  calc ∑ x, ∑ x', star (e t x) * star (d s x') * e s (x'.1, x.2) * d t (x.1, x'.2)
      = ∑ u', ∑ w, ∑ u, ∑ v, star (e t (u', w)) * star (d s (u, v)) * e s (u, w) * d t (u', v) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ u', ∑ u, ∑ w, ∑ v, star (e t (u', w)) * star (d s (u, v)) * e s (u, w) * d t (u', v) :=
        Finset.sum_congr rfl fun u' _ => Finset.sum_comm
    _ = ∑ u, ∑ u', ∑ w, ∑ v, star (e t (u', w)) * star (d s (u, v)) * e s (u, w) * d t (u', v) :=
        Finset.sum_comm
    _ = ∑ u, ∑ u', ∑ v, ∑ w, star (e t (u', w)) * star (d s (u, v)) * e s (u, w) * d t (u', v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        ring

lemma VQ_compact (s t : Fin 2) :
    ∑ x, ∑ x', star (e t x) * star (d s x') * e s (x.1, x'.2) * d t (x'.1, x.2) =
      ∑ v, ∑ v', (∑ u, star (d s (u, v)) * d t (u, v')) * (∑ w, e s (w, v) * star (e t (w, v'))) := by
  calc ∑ x, ∑ x', star (e t x) * star (d s x') * e s (x.1, x'.2) * d t (x'.1, x.2)
      = ∑ w, ∑ v', ∑ u, ∑ v, star (e t (w, v')) * star (d s (u, v)) * e s (w, v) * d t (u, v') := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ w, ∑ v', ∑ v, ∑ u, star (e t (w, v')) * star (d s (u, v)) * e s (w, v) * d t (u, v') :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v' _ => Finset.sum_comm
    _ = ∑ w, ∑ v, ∑ v', ∑ u, star (e t (w, v')) * star (d s (u, v)) * e s (w, v) * d t (u, v') :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ v, ∑ w, ∑ v', ∑ u, star (e t (w, v')) * star (d s (u, v)) * e s (w, v) * d t (u, v') :=
        Finset.sum_comm
    _ = ∑ v, ∑ v', ∑ w, ∑ u, star (e t (w, v')) * star (d s (u, v)) * e s (w, v) * d t (u, v') :=
        Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ v, ∑ v', ∑ u, ∑ w, star (e t (w, v')) * star (d s (u, v)) * e s (w, v) * d t (u, v') :=
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        ring

end main

section hside

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

lemma embUQ_form (ψ δ : (U × V) × Fin 2 → ℂ) :
    star δ ⬝ᵥ (embUQ ψ *ᵥ δ) =
      ∑ s, ∑ t, ∑ u, ∑ u', (∑ v, star (δ ((u, v), s)) * δ ((u', v), t)) *
        (∑ w, ψ ((u, w), s) * star (ψ ((u', w), t))) := by
  set S : U → Fin 2 → U → Fin 2 → ℂ := fun u s u' t => ∑ w, ψ ((u, w), s) * star (ψ ((u', w), t))
    with hS
  have h1 : star δ ⬝ᵥ (embUQ ψ *ᵥ δ) =
      ∑ u, ∑ v, ∑ s, ∑ u', ∑ t, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) := by
    simp only [dotProduct, Matrix.mulVec, embUQ, Matrix.of_apply, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_pos rfl]
      simp only [hS]
      ring
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg (Ne.symm hv'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  calc ∑ u, ∑ v, ∑ s, ∑ u', ∑ t, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t)
      = ∑ u, ∑ s, ∑ v, ∑ u', ∑ t, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, ∑ u', ∑ t, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, ∑ t, ∑ u', star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ t, ∑ v, ∑ u', star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ u, ∑ v, ∑ u', star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ u, ∑ u', ∑ v, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

lemma embVQ_form (ψ δ : (U × V) × Fin 2 → ℂ) :
    star δ ⬝ᵥ (embVQ ψ *ᵥ δ) =
      ∑ s, ∑ t, ∑ v, ∑ v', (∑ u, star (δ ((u, v), s)) * δ ((u, v'), t)) *
        (∑ w, ψ ((w, v), s) * star (ψ ((w, v'), t))) := by
  set S : V → Fin 2 → V → Fin 2 → ℂ := fun v s v' t => ∑ w, ψ ((w, v), s) * star (ψ ((w, v'), t))
    with hS
  have h1 : star δ ⬝ᵥ (embVQ ψ *ᵥ δ) =
      ∑ u, ∑ v, ∑ s, ∑ v', ∑ t, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) := by
    simp only [dotProduct, Matrix.mulVec, embVQ, Matrix.of_apply, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single u]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_pos rfl]
      simp only [hS]
      ring
    · intro u' _ hu'
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg (Ne.symm hu'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  calc ∑ u, ∑ v, ∑ s, ∑ v', ∑ t, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t)
      = ∑ u, ∑ s, ∑ v, ∑ v', ∑ t, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, ∑ v', ∑ t, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, ∑ t, ∑ v', star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ t, ∑ v, ∑ v', star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ u, ∑ v, ∑ v', star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ v, ∑ u, ∑ v', star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ v, ∑ v', ∑ u, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring

end hside

section ineq

lemma polar (a b : ℂ) : star b * a + star a * b = ((1 / 2 * (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

lemma G_real (b : Fin 2 → Fin 2 → ℂ) :
    ∑ s, ∑ t, star (b t s) * b s t =
      ((‖b 0 0‖ ^ 2 + ‖b 1 1‖ ^ 2 + 1 / 2 * (‖b 0 1 + b 1 0‖ ^ 2 - ‖b 0 1 - b 1 0‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Fin.sum_univ_two]
  have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, e]
  have h := polar (b 0 1) (b 1 0)
  push_cast at h ⊢
  linear_combination h

end ineq

section bound

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (e d : Fin 2 → U × V → ℂ)

lemma beta_sum {κ : Type} (q : Finset κ) (f : κ → Matrix (U × V) (U × V) ℂ) (s t : Fin 2) :
    beta e d (∑ i ∈ q, f i) s t = ∑ i ∈ q, beta e d (f i) s t := by
  simp only [beta, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma beta_smul (c : ℂ) (W : Matrix (U × V) (U × V) ℂ) (s t : Fin 2) :
    beta e d (c • W) s t = c * beta e d W s t := by
  simp only [beta, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_; ring

lemma Wm_symm (i j : U) (k l : V) : (Wm i j k l)ᵀ = Wm i j k l := by
  ext x y
  have h1 := congrFun (congrFun (Lm_skew i j) y.1) x.1
  have h2 := congrFun (congrFun (Lm_skew k l) y.2) x.2
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1 h2
  simp only [Matrix.transpose_apply, Wm, Matrix.kroneckerMap_apply]
  rw [h1, h2]; ring

lemma sum_Lm {W : Type} [Fintype W] [DecidableEq W] (f : W → W → ℂ) (a a' : W) :
    ∑ i, ∑ j, f i j * Lm i j a a' = f a a' - f a' a := by
  have e : ∀ i j, f i j * Lm i j a a' = (if a = i ∧ a' = j then (1 : ℂ) else 0) * f i j -
      (if a' = i ∧ a = j then (1 : ℂ) else 0) * f i j := by
    intro i j
    simp only [Lm, Matrix.of_apply]
    have : (if a = j ∧ a' = i then (1 : ℂ) else 0) = if a' = i ∧ a = j then 1 else 0 :=
      if_congr and_comm rfl rfl
    rw [this]; ring
  simp only [e, Finset.sum_sub_distrib, sum_ind]

lemma norm4 (a b c f : ℂ) : ‖a - b - (c - f)‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖f‖ ^ 2) := by
  have h1 : ‖a - b - (c - f)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖f‖ := by
    calc ‖a - b - (c - f)‖ ≤ ‖a - b‖ + ‖c - f‖ := norm_sub_le _ _
      _ ≤ (‖a‖ + ‖b‖) + (‖c‖ + ‖f‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ = _ := by ring
  have h0 := norm_nonneg (a - b - (c - f))
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖f‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖f‖), sq_nonneg (‖c‖ - ‖f‖), norm_nonneg a,
    norm_nonneg b, norm_nonneg c, norm_nonneg f]

lemma frob_K (c : U → U → V → V → ℂ) :
    frobSq (∑ i, ∑ j, ∑ k, ∑ l, star (c i j k l) • Wm i j k l) ≤
      16 * ∑ i, ∑ j, ∑ k, ∑ l, ‖c i j k l‖ ^ 2 := by
  set K := ∑ i, ∑ j, ∑ k, ∑ l, star (c i j k l) • Wm i j k l with hK
  have hent : ∀ x x' : U × V, K x x' =
      (star (c x.1 x'.1 x.2 x'.2) - star (c x.1 x'.1 x'.2 x.2)) -
        (star (c x'.1 x.1 x.2 x'.2) - star (c x'.1 x.1 x'.2 x.2)) := by
    intro x x'
    simp only [hK, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Wm,
      Matrix.kroneckerMap_apply]
    have e1 : ∀ i j, ∑ k, ∑ l, star (c i j k l) * (Lm i j x.1 x'.1 * Lm k l x.2 x'.2) =
        (star (c i j x.2 x'.2) - star (c i j x'.2 x.2)) * Lm i j x.1 x'.1 := by
      intro i j
      rw [← sum_Lm (fun k l => star (c i j k l)) x.2 x'.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [e1]
    exact sum_Lm (fun i j => star (c i j x.2 x'.2) - star (c i j x'.2 x.2)) x.1 x'.1
  unfold frobSq
  simp only [hent]
  calc ∑ x : U × V, ∑ x' : U × V, ‖star (c x.1 x'.1 x.2 x'.2) - star (c x.1 x'.1 x'.2 x.2) -
        (star (c x'.1 x.1 x.2 x'.2) - star (c x'.1 x.1 x'.2 x.2))‖ ^ 2
      ≤ ∑ x : U × V, ∑ x' : U × V, 4 * (‖c x.1 x'.1 x.2 x'.2‖ ^ 2 + ‖c x.1 x'.1 x'.2 x.2‖ ^ 2 +
          ‖c x'.1 x.1 x.2 x'.2‖ ^ 2 + ‖c x'.1 x.1 x'.2 x.2‖ ^ 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
        have := norm4 (star (c x.1 x'.1 x.2 x'.2)) (star (c x.1 x'.1 x'.2 x.2))
          (star (c x'.1 x.1 x.2 x'.2)) (star (c x'.1 x.1 x'.2 x.2))
        simpa only [norm_star] using this
    _ = 16 * ∑ i, ∑ j, ∑ k, ∑ l, ‖c i j k l‖ ^ 2 := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        have r : ∀ g : U → U → V → V → ℝ,
            ∑ x : U × V, ∑ x' : U × V, g x.1 x'.1 x.2 x'.2 = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l := by
          intro g
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
        have r1 := r (fun i j k l => ‖c i j k l‖ ^ 2)
        have r2 := r (fun i j k l => ‖c i j l k‖ ^ 2)
        have r3 := r (fun i j k l => ‖c j i k l‖ ^ 2)
        have r4 := r (fun i j k l => ‖c j i l k‖ ^ 2)
        rw [r1, r2, r3, r4]
        have s2 : ∑ i, ∑ j, ∑ k, ∑ l, ‖c i j l k‖ ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, ‖c i j k l‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        have s3 : ∑ i, ∑ j, ∑ k, ∑ l, ‖c j i k l‖ ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, ‖c i j k l‖ ^ 2 :=
          Finset.sum_comm
        have s4 : ∑ i, ∑ j, ∑ k, ∑ l, ‖c j i l k‖ ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, ‖c i j k l‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        rw [s2, s3, s4]; ring

lemma cs_vec {N : Type} [Fintype N] (a b : N → ℂ) :
    ‖∑ q, star (a q) * b q‖ ^ 2 ≤ (∑ q, ‖a q‖ ^ 2) * (∑ q, ‖b q‖ ^ 2) := by
  have h1 : ‖∑ q, star (a q) * b q‖ ≤ ∑ q, ‖a q‖ * ‖b q‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_mul, norm_star]
  have h3 : (∑ q, ‖a q‖ * ‖b q‖) ^ 2 ≤ (∑ q, ‖a q‖ ^ 2) * (∑ q, ‖b q‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h0 := norm_nonneg (∑ q, star (a q) * b q)
  have h4 : 0 ≤ ∑ q, ‖a q‖ * ‖b q‖ := Finset.sum_nonneg fun q _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [h1, h3]

/-- Step (III): the Kraus-coefficient bound from Theorem 4.2. -/
lemma bound3 (he : ∀ r s : Fin 2, ∑ x, star (e r x) * e s x = if r = s then 1 else 0) :
    ∑ i, ∑ j, ∑ k, ∑ l, ‖beta e d (Wm i j k l) 0 1 - beta e d (Wm i j k l) 1 0‖ ^ 2 ≤
      8 * ((∑ s, ∑ x, ‖d s x‖ ^ 2) - 1 / 2 * ‖∑ s, ∑ x, star (e s x) * d s x‖ ^ 2) := by
  set c : U → U → V → V → ℂ := fun i j k l => beta e d (Wm i j k l) 0 1 - beta e d (Wm i j k l) 1 0
    with hc
  set S := ∑ i, ∑ j, ∑ k, ∑ l, ‖c i j k l‖ ^ 2 with hS
  set K := ∑ i, ∑ j, ∑ k, ∑ l, star (c i j k l) • Wm i j k l with hK
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hKalt : K ∈ altTensor U V :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ =>
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Wm_alt i j k l)
  have hKT : Kᵀ = K := by
    simp only [hK, Matrix.transpose_sum, Matrix.transpose_smul, Wm_symm]
  have hsym : ∀ f g : U × V → ℂ, ∑ y, f y * (K *ᵥ g) y = ∑ y, (K *ᵥ f) y * g y := by
    intro f g
    have := Matrix.dotProduct_mulVec f K g
    simp only [dotProduct] at this
    rw [this]
    rw [← Matrix.mulVec_transpose, hKT]
  -- `bil K = S`
  have hbil : beta e d K 0 1 - beta e d K 1 0 = (S : ℂ) := by
    simp only [hK, beta_sum, beta_smul]
    rw [hS]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_sub]
    show star (c i j k l) * c i j k l = _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  -- vectors on `(U × V) × Fin 2`
  set δ' : (U × V) × Fin 2 → ℂ := fun q => d q.2 q.1 with hδ'
  set ψ' : (U × V) × Fin 2 → ℂ := fun q => e q.2 q.1 * ((Real.sqrt 2)⁻¹ : ℝ) with hψ'
  set χ : (U × V) × Fin 2 → ℂ := fun q =>
    if q.2 = 0 then -star ((K *ᵥ e 1) q.1) else star ((K *ᵥ e 0) q.1) with hχ
  have hsum2 : ∀ f : (U × V) × Fin 2 → ℂ, ∑ q, f q = ∑ y, (f (y, 0) + f (y, 1)) := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.sum_univ_two]
  have hχδ : ∑ q, star (χ q) * δ' q = (S : ℂ) := by
    rw [← hbil, hsum2]
    simp only [hχ, hδ', if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide), star_neg, star_star,
      beta]
    rw [hsym (e 0) (d 1), hsym (e 1) (d 0), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hχψ : ∑ q, star (χ q) * ψ' q = 0 := by
    rw [hsum2]
    simp only [hχ, hψ', if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide), star_neg, star_star]
    have h1 : ∑ y, (K *ᵥ e 1) y * e 0 y = ∑ y, (K *ᵥ e 0) y * e 1 y := by
      rw [← hsym (e 1) (e 0)]
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    have : ∑ y, (-(K *ᵥ e 1) y * (e 0 y * ((Real.sqrt 2)⁻¹ : ℝ)) +
        (K *ᵥ e 0) y * (e 1 y * ((Real.sqrt 2)⁻¹ : ℝ))) =
        ((Real.sqrt 2)⁻¹ : ℝ) * (∑ y, (K *ᵥ e 0) y * e 1 y - ∑ y, (K *ᵥ e 1) y * e 0 y) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [this, h1, sub_self, mul_zero]
  -- the residual vector
  set cψ := ∑ q, star (ψ' q) * δ' q with hcψ
  set r : (U × V) × Fin 2 → ℂ := fun q => δ' q - cψ * ψ' q with hr
  have hχr : ∑ q, star (χ q) * r q = (S : ℂ) := by
    simp only [hr, mul_sub, Finset.sum_sub_distrib]
    rw [hχδ]
    have : ∑ q, star (χ q) * (cψ * ψ' q) = cψ * ∑ q, star (χ q) * ψ' q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; ring
    rw [this, hχψ, mul_zero, sub_zero]
  -- norms
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
    intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hψn : ∑ q, star (ψ' q) * ψ' q = 1 := by
    rw [hsum2]
    have e2 : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring
    have : ∀ y, star (ψ' (y, 0)) * ψ' (y, 0) + star (ψ' (y, 1)) * ψ' (y, 1) =
        (1 / 2 : ℂ) * (star (e 0 y) * e 0 y + star (e 1 y) * e 1 y) := by
      intro y
      simp only [hψ', star_mul']
      rw [← e2]; ring
    simp only [this]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, he 0 0, he 1 1]
    simp; norm_num
  have hrr : ∑ q, ‖r q‖ ^ 2 = (∑ s, ∑ x, ‖d s x‖ ^ 2) - 1 / 2 * ‖∑ s, ∑ x, star (e s x) * d s x‖ ^ 2 := by
    have hδn : ∑ q, ‖δ' q‖ ^ 2 = ∑ s, ∑ x, ‖d s x‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcψv : cψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ s, ∑ x, star (e s x) * d s x := by
      rw [hcψ, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hψ', hδ', star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    have hcn : ‖cψ‖ ^ 2 = 1 / 2 * ‖∑ s, ∑ x, star (e s x) * d s x‖ ^ 2 := by
      rw [hcψv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    -- expand ‖δ' − c ψ'‖²
    have hexp : ∑ q, ‖r q‖ ^ 2 = ∑ q, ‖δ' q‖ ^ 2 - ‖cψ‖ ^ 2 := by
      simp only [hn]
      rw [← Complex.re_sum, ← Complex.re_sum]
      have : ∑ q, star (r q) * r q = ∑ q, star (δ' q) * δ' q - star cψ * cψ := by
        simp only [hr, star_sub, star_mul', sub_mul, mul_sub, Finset.sum_sub_distrib]
        have e1 : ∑ q, star cψ * star (ψ' q) * δ' q = star cψ * cψ := by
          rw [hcψ, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; ring
        have e2 : ∑ q, star (δ' q) * (cψ * ψ' q) = cψ * star cψ := by
          rw [hcψ, star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [star_mul', star_star]; ring
        have e3 : ∑ q, star cψ * star (ψ' q) * (cψ * ψ' q) = star cψ * cψ := by
          have : ∑ q, star cψ * star (ψ' q) * (cψ * ψ' q) =
              star cψ * cψ * ∑ q, star (ψ' q) * ψ' q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; ring
          rw [this, hψn, mul_one]
        rw [e1, e2, e3]; ring
      rw [this, Complex.sub_re, ← hn]
    rw [hexp, hδn, hcn]
  have hχn : ∑ q, ‖χ q‖ ^ 2 ≤ 1 / 2 * frobSq K := by
    have h45 := ((WernerNondistill.theorem_4_2 (U := U) (V := V)).1 K hKalt).2 (e 0) (e 1)
      (by rw [show star (e 0) ⬝ᵥ e 0 = ∑ x, star (e 0 x) * e 0 x from rfl, he]; simp)
      (by rw [show star (e 1) ⬝ᵥ e 1 = ∑ x, star (e 1 x) * e 1 x from rfl, he]; simp)
      (by rw [show star (e 0) ⬝ᵥ e 1 = ∑ x, star (e 0 x) * e 1 x from rfl, he]; simp)
    have : ∑ q, ‖χ q‖ ^ 2 = vecNormSq (K *ᵥ e 0) + vecNormSq (K *ᵥ e 1) := by
      rw [Fintype.sum_prod_type]
      unfold vecNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fin.sum_univ_two]
      simp only [hχ, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide), norm_neg, norm_star]
      ring
    rw [this]; exact h45
  have hFK := frob_K c
  rw [← hK] at hFK
  -- conclude
  have hcs := cs_vec χ r
  rw [hχr, Complex.norm_real, Real.norm_eq_abs, sq_abs, hrr] at hcs
  set D := (∑ s, ∑ x, ‖d s x‖ ^ 2) - 1 / 2 * ‖∑ s, ∑ x, star (e s x) * d s x‖ ^ 2 with hD
  have hD0 : 0 ≤ D := by rw [← hrr]; exact Finset.sum_nonneg fun q _ => sq_nonneg _
  have h1 : S ^ 2 ≤ (8 * S) * D := by
    calc S ^ 2 ≤ (∑ q, ‖χ q‖ ^ 2) * D := hcs
      _ ≤ (8 * S) * D := by
          apply mul_le_mul_of_nonneg_right _ hD0
          linarith
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

end bound

end P51aux

namespace P51aux

open WernerNondistill

section final

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

lemma Hpsi_herm (ψ : (U × V) × Fin 2 → ℂ) : (Hpsi ψ).IsHermitian := by
  have h1 : (pureProj ψ).IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q => ?_
    simp only [pureProj, Matrix.of_apply, star_mul', star_star]; ring
  have h2 : (embUQ ψ).IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q => ?_
    simp only [embUQ, Matrix.of_apply]
    by_cases h : q.1.2 = p.1.2
    · rw [if_pos h, if_pos h.symm, star_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [star_mul', star_star, mul_comm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), star_zero]
  have h3 : (embVQ ψ).IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q => ?_
    simp only [embVQ, Matrix.of_apply]
    by_cases h : q.1.1 = p.1.1
    · rw [if_pos h, if_pos h.symm, star_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [star_mul', star_star, mul_comm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), star_zero]
  unfold Hpsi
  refine ((Matrix.isHermitian_one.add ?_).sub h2).sub h3
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, h1.eq]
  simp

end final

end P51aux

open WernerNondistill P51aux in
/-- **Proposition 5.1** (qubit-marginal operator inequality). -/
theorem solution {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (ψ : (U × V) × Fin 2 → ℂ) (hψ : IsAdmissible ψ) : (Hpsi ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Hpsi_herm ψ, fun δ => ?_⟩
  set r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hr2
  have hr2n : r2 ≠ 0 := by
    rw [hr2]; exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hr2s : star r2 * r2 = 2 := by
    rw [hr2, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; ring
  set e : Fin 2 → U × V → ℂ := fun s x => r2 * ψ (x, s) with he_def
  set d : Fin 2 → U × V → ℂ := fun s x => δ (x, s) with hd_def
  have hψe : ∀ x s, ψ (x, s) = e s x / r2 := by
    intro x s; rw [he_def]; field_simp
  have he : ∀ r s : Fin 2, ∑ x, star (e r x) * e s x = if r = s then 1 else 0 := by
    intro r s
    have hm := congrFun (congrFun hψ.2 s) r
    simp only [qubitMarginal, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hm
    have : ∑ x, star (e r x) * e s x = (star r2 * r2) * ∑ x, ψ (x, s) * star (ψ (x, r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [he_def, star_mul']; ring
    rw [this, hm, hr2s]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]
  -- the scalar ingredients
  set nd := ∑ s, ∑ x, ‖d s x‖ ^ 2 with hnd
  set ip := ∑ s, ∑ x, star (e s x) * d s x with hip
  have hn : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- quadratic form of `H_ψ`
  have hI : star δ ⬝ᵥ δ = (nd : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hn, hnd]
    push_cast
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hP : star δ ⬝ᵥ (pureProj ψ *ᵥ δ) = (1 / 2 : ℂ) * (ip * star ip) := by
    have hc : ∑ q, star (ψ q) * δ q = ip / r2 := by
      rw [hip, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hψe, hd_def]
      simp only [star_div₀, hr2, Complex.star_def, Complex.conj_ofReal]
      ring
    have h1 : star δ ⬝ᵥ (pureProj ψ *ᵥ δ) = star (∑ q, star (ψ q) * δ q) * ∑ q, star (ψ q) * δ q := by
      have e1 : star (∑ q, star (ψ q) * δ q) = ∑ p, star (δ p) * ψ p := by
        rw [star_sum]; refine Finset.sum_congr rfl fun p _ => ?_; rw [star_mul', star_star, mul_comm]
      rw [e1, Finset.sum_mul]
      simp only [dotProduct, Matrix.mulVec, pureProj, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    have hsr : star r2 = r2 := by rw [hr2, Complex.star_def, Complex.conj_ofReal]
    have h2 : r2 * r2 = 2 := by rw [← hr2s, hsr]
    rw [h1, hc, star_div₀, hsr, div_mul_div_comm, h2]
    ring
  have hU : star δ ⬝ᵥ (embUQ ψ *ᵥ δ) = (1 / 2 : ℂ) * ∑ s, ∑ t, ∑ x, ∑ x',
      star (e t x) * star (d s x') * e s (x'.1, x.2) * d t (x.1, x'.2) := by
    rw [embUQ_form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [UQ_compact, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have : ∑ w, ψ ((u, w), s) * star (ψ ((u', w), t)) =
        (1 / 2 : ℂ) * ∑ w, e s (u, w) * star (e t (u', w)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hψe, hψe, star_div₀]
      rw [show star r2 = r2 by rw [hr2, Complex.star_def, Complex.conj_ofReal]]
      have h2 : r2 * r2 = 2 := by
        rw [← hr2s, show star r2 = r2 by rw [hr2, Complex.star_def, Complex.conj_ofReal]]
      field_simp
      rw [show r2 ^ 2 = r2 * r2 by ring, h2]
      ring
    rw [this]
    simp only [hd_def]
    ring
  have hV : star δ ⬝ᵥ (embVQ ψ *ᵥ δ) = (1 / 2 : ℂ) * ∑ s, ∑ t, ∑ x, ∑ x',
      star (e t x) * star (d s x') * e s (x.1, x'.2) * d t (x'.1, x.2) := by
    rw [embVQ_form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [VQ_compact, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    have : ∑ w, ψ ((w, v), s) * star (ψ ((w, v'), t)) =
        (1 / 2 : ℂ) * ∑ w, e s (w, v) * star (e t (w, v')) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hψe, hψe, star_div₀]
      rw [show star r2 = r2 by rw [hr2, Complex.star_def, Complex.conj_ofReal]]
      have h2 : r2 * r2 = 2 := by
        rw [← hr2s, show star r2 = r2 by rw [hr2, Complex.star_def, Complex.conj_ofReal]]
      field_simp
      rw [show r2 ^ 2 = r2 * r2 by ring, h2]
      ring
    rw [this]
    simp only [hd_def]
    ring
  have hB := stepB e d he
  have hnd' : ∑ s, ∑ x, star (d s x) * d s x = (nd : ℂ) := by
    simp only [hn, hnd]; push_cast; rfl
  rw [hnd'] at hB
  -- G per Kraus operator
  set β : U → U → V → V → Fin 2 → Fin 2 → ℂ := fun i j k l => beta e d (Wm i j k l) with hβ
  have hG : ∀ i j k l, ∑ s, ∑ t, star (beta e d (Wm i j k l) t s) * beta e d (Wm i j k l) s t =
      ((‖β i j k l 0 0‖ ^ 2 + ‖β i j k l 1 1‖ ^ 2 + 1 / 2 * (‖β i j k l 0 1 + β i j k l 1 0‖ ^ 2 -
        ‖β i j k l 0 1 - β i j k l 1 0‖ ^ 2) : ℝ) : ℂ) := fun i j k l => G_real (β i j k l)
  set R : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, (‖β i j k l 0 0‖ ^ 2 + ‖β i j k l 1 1‖ ^ 2 +
    1 / 2 * (‖β i j k l 0 1 + β i j k l 1 0‖ ^ 2 - ‖β i j k l 0 1 - β i j k l 1 0‖ ^ 2)) with hR
  have hGt : ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, ∑ t, star (beta e d (Wm i j k l) t s) * beta e d (Wm i j k l) s t =
      (R : ℂ) := by
    simp only [hG, hR]; push_cast; rfl
  rw [hGt] at hB
  have hip2 : ip * star ip = ((‖ip‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hn]
  rw [hip2] at hB
  -- the quadratic form
  have hform : star δ ⬝ᵥ (Hpsi ψ *ᵥ δ) = ((1 / 8 * R + 1 / 2 * nd - 1 / 4 * ‖ip‖ ^ 2 : ℝ) : ℂ) := by
    unfold Hpsi
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hI, hP, hU, hV, hip2]
    have h4 : (R : ℂ) = 4 * ((nd : ℂ) -
        (∑ s, ∑ t, ∑ x, ∑ x', star (e t x) * star (d s x') * e s (x.1, x'.2) * d t (x'.1, x.2)) -
        (∑ s, ∑ t, ∑ x, ∑ x', star (e t x) * star (d s x') * e s (x'.1, x.2) * d t (x.1, x'.2)) +
        ((‖ip‖ ^ 2 : ℝ) : ℂ)) := hB
    have h4' := h4
    push_cast at h4' ⊢
    rw [h4']
    ring
  rw [hform]
  apply Complex.zero_le_real.mpr
  -- the real inequality
  have hb3 := bound3 e d he
  have hlow : ∀ i j k l, -(1 / 2) * ‖β i j k l 0 1 - β i j k l 1 0‖ ^ 2 ≤
      ‖β i j k l 0 0‖ ^ 2 + ‖β i j k l 1 1‖ ^ 2 + 1 / 2 * (‖β i j k l 0 1 + β i j k l 1 0‖ ^ 2 -
        ‖β i j k l 0 1 - β i j k l 1 0‖ ^ 2) := by
    intro i j k l
    nlinarith [sq_nonneg ‖β i j k l 0 0‖, sq_nonneg ‖β i j k l 1 1‖,
      sq_nonneg ‖β i j k l 0 1 + β i j k l 1 0‖]
  have hRlow : -(1 / 2) * ∑ i, ∑ j, ∑ k, ∑ l, ‖β i j k l 0 1 - β i j k l 1 0‖ ^ 2 ≤ R := by
    rw [hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => hlow i j k l
  have hb3' : ∑ i, ∑ j, ∑ k, ∑ l, ‖β i j k l 0 1 - β i j k l 1 0‖ ^ 2 ≤
      8 * (nd - 1 / 2 * ‖ip‖ ^ 2) := hb3
  nlinarith
