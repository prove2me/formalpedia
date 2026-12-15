-- Prove2me | solution 1 for HypercliqueFalse.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:36:25.124571+00:00
-- url     : https://prove2.me/submissions/fad686a6-44b8-4e39-805e-4b6ca839b71a

import Mathlib
import Definitions.hex_b4.hex_7b.Def_HypercliqueFalse_tPoly
import Definitions.hex_51.hex_b8.Def_HypercliqueFalse_firstMain
import Definitions.hex_72.hex_8b.Def_HypercliqueFalse_firstCorr
import Definitions.hex_33.hex_90.Def_HypercliqueFalse_secondMain
import Definitions.hex_3d.hex_e4.Def_HypercliqueFalse_secondCorr

set_option autoImplicit false

open HypercliqueFalse

/-- the tuple `r` with entry `ℓ` removed -/
def hcDel {h n : ℕ} (r : Fin (h - 3) → Fin n) (ℓ : Fin (h - 3)) : Fin (h - 4) → Fin n :=
  fun j => r ⟨if (j : ℕ) < ℓ then j else j + 1, by
    have := j.isLt; have := ℓ.isLt; split <;> omega⟩

/-- the summand of `tPoly` at fixed `x₁, x₂, x₃, x₄, r` -/
def hcTerm {h N M a b c n : ℕ} (T : TData h N M a b c n)
    (x₁ : Fin M) (x₂ x₃ : Fin N) (x₄ : Fin M) (r : Fin (h - 3) → Fin n) : ℤ :=
  ∑ α : Fin a, ∑ β : Fin b, ∑ γ : Fin c,
    (T.A x₁ x₂ x₃ r * T.B x₁ x₂ x₄ r) α β * T.C x₁ x₃ x₄ r β γ * T.D x₂ x₃ x₄ r γ α *
      ∏ ℓ : Fin (h - 3), T.E ℓ x₁ x₂ x₃ x₄ (hcDel r ℓ) α β γ

theorem hc_tPoly_eq {h N M a b c n : ℕ} (T : TData h N M a b c n) :
    tPoly T = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ r, hcTerm T x₁ x₂ x₃ x₄ r := rfl

theorem hc_tri {q : ℕ} (s : Fin q → Fin q → ℤ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (s i j + s j i) = ∑ i, ∑ j, s i j - ∑ i, s i i := by
  have hsplit : ∀ i, ∑ j, s i j = ∑ j ∈ Finset.Iio i, s i j + s i i + ∑ j ∈ Finset.Ioi i, s i j := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i)]
    have h1 : Finset.filter (fun j => j < i) Finset.univ = Finset.Iio i := by ext; simp
    have h2 : Finset.filter (fun j => ¬ j < i) Finset.univ = insert i (Finset.Ioi i) := by
      ext j; simp [le_iff_eq_or_lt]
    rw [h1, h2, Finset.sum_insert (by simp)]; ring
  have hcomm : ∑ i, ∑ j ∈ Finset.Iio i, s i j = ∑ j, ∑ i ∈ Finset.Ioi j, s i j := by
    apply Finset.sum_comm'
    intro i j; simp
  simp only [hsplit, Finset.sum_add_distrib, hcomm]
  ring

theorem hc_abs {q a b : ℕ} (x y : Fin q → Fin q → Fin a → Fin b → ℤ) :
    ∑ i, ∑ j, ∑ α, ∑ β, x i j α β * y i j α β =
      ∑ g, ∑ j, ∑ α, ∑ β, x g j α β * y j g α β +
        ∑ i, ∑ j ∈ Finset.Ioi i, ∑ α, ∑ β,
          (x i j α β - x j i α β) * (y i j α β - y j i α β) := by
  have key : ∀ i j, ∑ α, ∑ β, (x i j α β - x j i α β) * (y i j α β - y j i α β) =
      ((∑ α, ∑ β, x i j α β * y i j α β) - ∑ α, ∑ β, x i j α β * y j i α β) +
      ((∑ α, ∑ β, x j i α β * y j i α β) - ∑ α, ∑ β, x j i α β * y i j α β) := by
    intro i j
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  simp only [key]
  rw [hc_tri (fun i j => (∑ α, ∑ β, x i j α β * y i j α β) - ∑ α, ∑ β, x i j α β * y j i α β)]
  simp only [Finset.sum_sub_distrib]
  ring

theorem hc_swap5 {ι A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (S : Finset ι) (f : ι → A → B → C → D → E → ℤ) :
    ∑ s ∈ S, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f s a b c d e =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ s ∈ S, f s a b c d e := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

theorem hc_push2 {I J X : Type*} [Fintype I] [Fintype J] [Fintype X] (g : I → J → X → ℤ) :
    ∑ i, ∑ j, ∑ x, g i j x = ∑ x, ∑ i, ∑ j, g i j x := by
  calc ∑ i, ∑ j, ∑ x, g i j x = ∑ i, ∑ x, ∑ j, g i j x :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem hc_split {N' q : ℕ} (f : Fin (N' * q) → ℤ) :
    ∑ x, f x = ∑ y, ∑ i, f (finProdFinEquiv (y, i)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- combine the sums on the right-hand side -/
theorem hc_rhs {q : ℕ} {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] (m : Fin q → A → B → C → D → E → ℤ) (k : Fin q → Fin q → A → B → C → D → E → ℤ) :
    ∑ g, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, m g a b c d e +
      ∑ i, ∑ j ∈ Finset.Ioi i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, k i j a b c d e =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, (∑ g, m g a b c d e + ∑ i, ∑ j ∈ Finset.Ioi i, k i j a b c d e) := by
  have e1 := hc_swap5 Finset.univ m
  have e2 := hc_swap5 Finset.univ (fun i a b c d e => ∑ j ∈ Finset.Ioi i, k i j a b c d e)
  have : ∀ i, ∑ j ∈ Finset.Ioi i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, k i j a b c d e =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ j ∈ Finset.Ioi i, k i j a b c d e := fun i => hc_swap5 _ _
  simp only [this]
  rw [e1, e2]
  simp only [← Finset.sum_add_distrib]

theorem hc_pt1 {h N' q M a b c n : ℕ} (T : TData h (N' * q) M a b c n)
    (x₁ : Fin M) (y₂ y₃ : Fin N') (x₄ : Fin M) (r : Fin (h - 3) → Fin n) :
    ∑ i, ∑ j, hcTerm T x₁ (finProdFinEquiv (y₂, i)) (finProdFinEquiv (y₃, j)) x₄ r =
      ∑ g, hcTerm (firstMain T g) x₁ y₂ y₃ x₄ r +
        ∑ i, ∑ j ∈ Finset.Ioi i, hcTerm (firstCorr T i j) x₁ y₂ y₃ x₄ r := by
  set x : Fin q → Fin q → Fin a → Fin b → ℤ := fun i j α β =>
    (T.A x₁ (finProdFinEquiv (y₂, i)) (finProdFinEquiv (y₃, j)) r *
      T.B x₁ (finProdFinEquiv (y₂, i)) x₄ r) α β with hx
  set y : Fin q → Fin q → Fin a → Fin b → ℤ := fun i j α β =>
    ∑ γ, T.C x₁ (finProdFinEquiv (y₃, j)) x₄ r β γ *
      T.D (finProdFinEquiv (y₂, i)) (finProdFinEquiv (y₃, j)) x₄ r γ α *
      ∏ ℓ, T.E ℓ x₁ (finProdFinEquiv (y₂, i)) (finProdFinEquiv (y₃, j)) x₄ (hcDel r ℓ) α β γ with hy
  have h1 : ∀ i j, hcTerm T x₁ (finProdFinEquiv (y₂, i)) (finProdFinEquiv (y₃, j)) x₄ r =
      ∑ α, ∑ β, x i j α β * y i j α β := by
    intro i j
    simp only [hcTerm, hx, hy, Finset.mul_sum, mul_assoc]
  have h2 : ∀ g, hcTerm (firstMain T g) x₁ y₂ y₃ x₄ r = ∑ j, ∑ α, ∑ β, x g j α β * y j g α β := by
    intro g
    unfold hcTerm
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => ?_
    simp only [hx, hy, firstMain, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply,
      Finset.mul_sum, mul_assoc]
  have h3 : ∀ i j, hcTerm (firstCorr T i j) x₁ y₂ y₃ x₄ r =
      ∑ α, ∑ β, (x i j α β - x j i α β) * (y i j α β - y j i α β) := by
    intro i j
    unfold hcTerm
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hX : ((firstCorr T i j).A x₁ y₂ y₃ r * (firstCorr T i j).B x₁ y₂ x₄ r) α β =
        x i j α β - x j i α β := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [hx, firstCorr, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply]
      simp [sub_eq_add_neg]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [hX]
    simp only [hy, firstCorr, Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [if_true, Fin.isValue, one_ne_zero, if_false, mul_sub, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    simp only [mul_neg, neg_mul, mul_assoc, sub_eq_add_neg]
    rw [Finset.sum_add_distrib]
  simp only [h1, h2, h3]
  exact hc_abs x y

theorem hc_pt2 {h N M' q a b c n : ℕ} (T : TData h N (M' * q) a b c n)
    (y₁ : Fin M') (x₂ x₃ : Fin N) (y₄ : Fin M') (r : Fin (h - 3) → Fin n) :
    ∑ i, ∑ j, hcTerm T (finProdFinEquiv (y₁, i)) x₂ x₃ (finProdFinEquiv (y₄, j)) r =
      ∑ g, hcTerm (secondMain T g) y₁ x₂ x₃ y₄ r +
        ∑ i, ∑ j ∈ Finset.Ioi i, hcTerm (secondCorr T i j) y₁ x₂ x₃ y₄ r := by
  set x : Fin q → Fin q → Fin a → Fin b → ℤ := fun i j α β =>
    (T.A (finProdFinEquiv (y₁, i)) x₂ x₃ r *
      T.B (finProdFinEquiv (y₁, i)) x₂ (finProdFinEquiv (y₄, j)) r) α β with hx
  set y : Fin q → Fin q → Fin a → Fin b → ℤ := fun i j α β =>
    ∑ γ, T.C (finProdFinEquiv (y₁, i)) x₃ (finProdFinEquiv (y₄, j)) r β γ *
      T.D x₂ x₃ (finProdFinEquiv (y₄, j)) r γ α *
      ∏ ℓ, T.E ℓ (finProdFinEquiv (y₁, i)) x₂ x₃ (finProdFinEquiv (y₄, j)) (hcDel r ℓ) α β γ with hy
  have h1 : ∀ i j, hcTerm T (finProdFinEquiv (y₁, i)) x₂ x₃ (finProdFinEquiv (y₄, j)) r =
      ∑ α, ∑ β, x i j α β * y i j α β := by
    intro i j
    simp only [hcTerm, hx, hy, Finset.mul_sum, mul_assoc]
  have h2 : ∀ g, hcTerm (secondMain T g) y₁ x₂ x₃ y₄ r = ∑ j, ∑ α, ∑ β, x g j α β * y j g α β := by
    intro g
    have hc : ∑ j, ∑ α, ∑ β, x g j α β * y j g α β = ∑ α, ∑ j, ∑ β, x g j α β * y j g α β :=
      Finset.sum_comm
    rw [hc]
    unfold hcTerm
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [hx, hy, secondMain, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply,
      Finset.mul_sum, mul_assoc]
  have h3 : ∀ i j, hcTerm (secondCorr T i j) y₁ x₂ x₃ y₄ r =
      ∑ α, ∑ β, (x i j α β - x j i α β) * (y i j α β - y j i α β) := by
    intro i j
    unfold hcTerm
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hX : ((secondCorr T i j).A y₁ x₂ x₃ r * (secondCorr T i j).B y₁ x₂ y₄ r) α β =
        x i j α β - x j i α β := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [hx, secondCorr, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply]
      simp [sub_eq_add_neg]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [hX]
    simp only [hy, secondCorr, Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [if_true, Fin.isValue, one_ne_zero, if_false, mul_sub, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    simp only [mul_neg, neg_mul, mul_assoc, sub_eq_add_neg]
    rw [Finset.sum_add_distrib]
  simp only [h1, h2, h3]
  exact hc_abs x y

theorem solution (h q : ℕ) (hh : 3 ≤ h) :
    (∀ (N' M a b c n : ℕ) (T : TData h (N' * q) M a b c n),
      tPoly T = ∑ g, tPoly (firstMain T g) + ∑ i, ∑ j ∈ Finset.Ioi i, tPoly (firstCorr T i j)) ∧
    (∀ (N M' a b c n : ℕ) (T : TData h N (M' * q) a b c n),
      tPoly T = ∑ g, tPoly (secondMain T g) + ∑ i, ∑ j ∈ Finset.Ioi i, tPoly (secondCorr T i j)) := by
  constructor
  · intro N' M a b c n T
    simp only [hc_tPoly_eq]
    rw [hc_rhs]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [hc_split]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    simp only [hc_split (N' := N') (q := q)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₃ _ => ?_
    rw [hc_push2]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    rw [hc_push2]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact hc_pt1 T x₁ y₂ y₃ x₄ r
  · intro N M' a b c n T
    simp only [hc_tPoly_eq]
    rw [hc_rhs]
    rw [hc_split]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    simp only [hc_split (N' := M') (q := q)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₄ _ => ?_
    rw [hc_push2]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact hc_pt2 T y₁ x₂ x₃ y₄ r
