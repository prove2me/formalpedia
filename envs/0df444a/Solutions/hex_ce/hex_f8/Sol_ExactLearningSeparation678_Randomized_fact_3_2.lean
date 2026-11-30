-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.fact_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:40:55.005677+00:00
-- url     : https://prove2.me/submissions/0c74f873-c76d-4da4-a71d-72e9ba025a23

import Definitions.hex_2a.hex_28.Def_ExactLearningSeparation678_Randomized_Construction
import Definitions.hex_4e.hex_c3.Def_ExactLearningSeparation678_Randomized_Observations

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.Fact32

lemma card_F (m : Size) : Fintype.card (F m) = (t m) ^ 6 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (6 * m.val) (by have := m.property; omega)]
  simp only [t]; rw [← pow_mul]; ring_nf

lemma card_Label (m : Size) : Fintype.card (Label m) = (t m) ^ 2 := by
  simp only [Label, Fintype.card_fun, ZMod.card, Fintype.card_fin, t]
  rw [← pow_mul]; ring_nf

noncomputable def truncHom (m : Size) : F m →+ Label m where
  toFun := trunc m
  map_zero' := by funext i; simp [trunc]
  map_add' := by intro v w; funext i; simp [trunc]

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

lemma fiber_card (m : Size) (z : Label m) :
    (Finset.univ.filter (fun v => trunc m v = z)).card = (t m) ^ 4 := by
  have hall : ∀ z' : Label m, (Finset.univ.filter (fun v => trunc m v = z')).card =
      (Finset.univ.filter (fun v => trunc m v = 0)).card := by
    intro z'
    have := AddMonoidHom.card_fiber_eq_of_mem_range (truncHom m) (trunc_surj m z') (trunc_surj m 0)
    convert this using 2 <;> rfl
  have hsum : Fintype.card (F m) = ∑ z' : Label m,
      (Finset.univ.filter (fun v => trunc m v = z')).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
  simp only [hall, Finset.sum_const, Finset.card_univ, card_Label, card_F, smul_eq_mul] at hsum
  rw [hall z]
  have ht : 0 < t m := by simp only [t]; positivity
  have : (t m) ^ 6 = (t m) ^ 2 * (t m) ^ 4 := by ring
  rw [this] at hsum
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) hsum).symm

end ExactLearningSeparation678.Randomized.Fact32

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.Fact32 in
theorem solution (m : Size) :
    (∀ z : Label m, (Finset.univ.filter (fun v => trunc m v = z)).card = (t m) ^ 4) ∧
    (PMF.uniformOfFintype (F m)).map (trunc m) = PMF.uniformOfFintype (Label m) := by
  refine ⟨fiber_card m, ?_⟩
  ext z
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter (fun a => z = trunc m a)) =
      (Finset.univ.filter (fun v => trunc m v = z)) := by
    ext v; simp [eq_comm]
  rw [this, Finset.sum_const, fiber_card, card_F, card_Label, nsmul_eq_mul]
  have ht : (0 : ENNReal) < (t m : ENNReal) := by
    have : 0 < t m := by simp only [t]; positivity
    exact_mod_cast this
  have ht' : (t m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  push_cast
  set a : ENNReal := (t m : ENNReal)
  have ha0 : a ≠ 0 := ht.ne'
  rw [show a ^ 6 = a ^ 4 * a ^ 2 by ring,
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ ha0)) (Or.inl (ENNReal.pow_ne_top ht')),
    ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ ha0) (ENNReal.pow_ne_top ht'), one_mul]
