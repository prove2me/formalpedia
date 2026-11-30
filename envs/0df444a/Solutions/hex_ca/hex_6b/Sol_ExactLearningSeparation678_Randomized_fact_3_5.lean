-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.fact_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:02:35.483935+00:00
-- url     : https://prove2.me/submissions/359b4605-aae5-4ece-8204-330b22193eec

import Definitions.hex_2a.hex_28.Def_ExactLearningSeparation678_Randomized_Construction
import Definitions.hex_4e.hex_c3.Def_ExactLearningSeparation678_Randomized_Observations

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.Fact35

open Polynomial

/-- An affine map with surjective linear part pushes the uniform law to the uniform law. -/
lemma map_affine_uniform {G H : Type} [AddCommGroup G] [Fintype G] [Nonempty G] [AddCommGroup H]
    [Fintype H] [Nonempty H] [DecidableEq H] (φ : G →+ H) (hφ : Function.Surjective φ) (c : H) :
    (PMF.uniformOfFintype G).map (fun g => φ g + c) = PMF.uniformOfFintype H := by
  have hall : ∀ h : H, (Finset.univ.filter (fun g => φ g = h)).card =
      (Finset.univ.filter (fun g => φ g = 0)).card := fun h =>
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ h) (hφ 0)
  set k := (Finset.univ.filter (fun g => φ g = 0)).card
  have hsum : Fintype.card G = ∑ h : H, (Finset.univ.filter (fun g => φ g = h)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
  simp only [hall, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  ext h
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.univ.filter (fun g => h = φ g + c)) =
      (Finset.univ.filter (fun g => φ g = h - c)) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro e; rw [e]; abel
    · intro e; rw [e]; abel
  rw [hf, hall, hsum]
  have hk : k ≠ 0 := by
    intro hk0; rw [hk0, mul_zero] at hsum; exact Fintype.card_ne_zero hsum
  have hH : Fintype.card H ≠ 0 := Fintype.card_ne_zero
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast hH)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((Fintype.card H : ENNReal))⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hk) (ENNReal.natCast_ne_top _), one_mul]

lemma trunc_add (m : Size) (v w : F m) : trunc m (v + w) = trunc m v + trunc m w := by
  funext i; simp [trunc]

lemma trunc_surj (m : Size) : Function.Surjective (trunc m) := by
  intro z
  refine ⟨(binaryBasis m).equivFun.symm
    (fun i => if h : i.val < 2 * m.val then z ⟨i.val, h⟩ else 0), ?_⟩
  funext i
  simp only [trunc]
  have : (binaryBasis m).repr ((binaryBasis m).equivFun.symm
      (fun i => if h : i.val < 2 * m.val then z ⟨i.val, h⟩ else 0)) =
      (binaryBasis m).equivFun ((binaryBasis m).equivFun.symm
      (fun i => if h : i.val < 2 * m.val then z ⟨i.val, h⟩ else 0)) := rfl
  rw [this, LinearEquiv.apply_symm_apply]
  simp [i.isLt]

noncomputable def linPart (m : Size) {r : ℕ} (ys : Fin r → F m) : Coeff m →+ (Fin r → Label m) where
  toFun a i := trunc m (∑ j : Fin (t m), a j * ys i ^ j.val)
  map_zero' := by funext i k; simp [trunc]
  map_add' := by
    intro a b; funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, trunc_add]

lemma pTrunc_eq (m : Size) {r : ℕ} (ys : Fin r → F m) (a : Coeff m) :
    (fun i => pTrunc m a (ys i)) = linPart m ys a + (fun i => trunc m (ys i ^ t m)) := by
  funext i
  simp only [pTrunc, polynomial, linPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [trunc_add, add_comm]

lemma linPart_surj (m : Size) {r : ℕ} (hr : r ≤ t m) (ys : Fin r → F m)
    (hys : Function.Injective ys) : Function.Surjective (linPart m ys) := by
  intro z
  choose v hv using fun i => trunc_surj m (z i)
  set p := Lagrange.interpolate (Finset.univ : Finset (Fin r)) ys v
  have hinj : Set.InjOn ys (Finset.univ : Finset (Fin r)) := fun x _ y _ h => hys h
  have hdeg : p.degree < r := by
    have := Lagrange.degree_interpolate_lt (r := v) hinj
    rw [Finset.card_univ, Fintype.card_fin] at this; exact this
  have ht : 0 < t m := by simp only [t]; positivity
  have hnat : p.natDegree < t m := by
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]; exact ht
    · rw [natDegree_lt_iff_degree_lt hp]
      exact lt_of_lt_of_le hdeg (by exact_mod_cast hr)
  refine ⟨fun j => p.coeff j.val, ?_⟩
  funext i
  simp only [linPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * ys i ^ k), ← eval_eq_sum_range' hnat]
  rw [Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i), hv]

end ExactLearningSeparation678.Randomized.Fact35

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.Fact35 in
theorem solution (m : Size) (r : ℕ) (hr : r ≤ t m) (ys : Fin r → F m)
    (hys : Function.Injective ys) :
    (PMF.uniformOfFintype (Coeff m)).map (fun a i => pTrunc m a (ys i)) =
      PMF.uniformOfFintype (Fin r → Label m) := by
  have : (fun a i => pTrunc m a (ys i)) =
      (fun a => linPart m ys a + (fun i => trunc m (ys i ^ t m))) := by
    funext a; exact pTrunc_eq m ys a
  rw [this]
  exact map_affine_uniform _ (linPart_surj m hr ys hys) _
