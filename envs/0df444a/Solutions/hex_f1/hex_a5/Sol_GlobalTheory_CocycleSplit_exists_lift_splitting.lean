-- Prove2me | solution 1 for GlobalTheory.CocycleSplit.exists_lift_splitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:27:05.264049+00:00
-- url     : https://prove2.me/submissions/ec011aa0-05f4-477e-8077-035b84a35743

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_72.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfTwistedBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GlobalTheory.CocycleSplit
section SquareZero
variable {B : Type} [CommRing B] {I : Ideal B}
private lemma mul_eq_zero_of_mem_of_sq_eq_bot (hI : I ^ 2 = ⊥) {s t : B} (hs : s ∈ I) (ht : t ∈ I) :
    s * t = 0 := by
  have h : s * t ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hs ht
  rw [hI] at h
  exact (Submodule.mem_bot B).1 h
private lemma isUnit_of_isUnit_quotient_of_sq_eq_bot (hI : I ^ 2 = ⊥) {a : B} (h : IsUnit (Ideal.Quotient.mk I a)) :
    IsUnit a := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hm : a * w - 1 ∈ I := Ideal.Quotient.eq.1 (by rw [map_mul, map_one]; exact hv)
  have hsq : (a * w - 1) * (a * w - 1) = 0 := mul_eq_zero_of_mem_of_sq_eq_bot hI hm hm
  have h : a * (w * (2 - a * w)) = 1 := by linear_combination (-1 : B) * hsq
  exact ⟨⟨a, w * (2 - a * w), h, by rw [mul_comm]; exact h⟩, rfl⟩
end SquareZero
end GlobalTheory.CocycleSplit
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.CocycleSplit
variable {B : Type} [CommRing B] {I : Ideal B}
namespace GlobalTheory.CocycleSplit
theorem _root_.solution (hI : I ^ 2 = ⊥) {C : Type} [CommGroup C] [Finite C]
    (hN : IsUnit ((Nat.card C : ℕ) : B)) (c : C → C → Bˣ)
    (hc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) (b : C → B ⧸ I)
    (hb : ∀ x, IsUnit (b x))
    (hbc : ∀ x y, Ideal.Quotient.mk I (c x y) * b (x * y) = b x * b y) :
    ∃ a : C → B, (∀ x, Ideal.Quotient.mk I (a x) = b x) ∧ ∀ x y, c x y * a (x * y) = a x * a y := by
  classical
  have := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card] at hN
  choose a₀ ha₀ using fun x => Ideal.Quotient.mk_surjective (b x)
  have hu : ∀ x, IsUnit (a₀ x) := fun x => isUnit_of_isUnit_quotient_of_sq_eq_bot hI (by rw [ha₀]; exact hb x)
  set δ : C → C → B := fun x y =>
    ((c x y : B) * a₀ (x * y) - a₀ x * a₀ y) * ↑(hu x).unit⁻¹ * ↑(hu y).unit⁻¹ with hδeq
  have hδI : ∀ x y, δ x y ∈ I := by
    intro x y
    refine I.mul_mem_right _ (I.mul_mem_right _ (Ideal.Quotient.eq.1 ?_))
    rw [map_mul, map_mul, ha₀, ha₀, ha₀]
    exact hbc x y
  have hδ : ∀ x y, (c x y : B) * a₀ (x * y) = a₀ x * a₀ y + a₀ x * a₀ y * δ x y := by
    intro x y
    have h1 := (hu x).mul_val_inv
    have h2 := (hu y).mul_val_inv
    simp only [hδeq]
    linear_combination (-((c x y : B) * a₀ (x * y) - a₀ x * a₀ y) * (a₀ y * ↑(hu y).unit⁻¹)) * h1
      - ((c x y : B) * a₀ (x * y) - a₀ x * a₀ y) * h2
  have hco : ∀ x y z, δ x y + δ (x * y) z = δ y z + δ x (y * z) := by
    intro x y z
    have hP : IsUnit (a₀ x * a₀ y * a₀ z) := ((hu x).mul (hu y)).mul (hu z)
    have E : (c x y : B) * c (x * y) z = c y z * c x (y * z) := by
      have := congrArg (fun t : Bˣ => (t : B)) (hc x y z)
      simpa using this
    have h12 := mul_eq_zero_of_mem_of_sq_eq_bot hI (hδI x y) (hδI (x * y) z)
    have h34 := mul_eq_zero_of_mem_of_sq_eq_bot hI (hδI y z) (hδI x (y * z))
    have A := hδ x y
    have Bq := hδ (x * y) z
    have Cq := hδ y z
    have D := hδ x (y * z)
    rw [mul_assoc x y z] at Bq
    have key : a₀ x * a₀ y * a₀ z * (δ x y + δ (x * y) z - (δ y z + δ x (y * z))) = 0 := by
      linear_combination a₀ (x * (y * z)) * E - (c x y : B) * Bq
        - a₀ z * (1 + δ (x * y) z) * A + (c y z : B) * D + a₀ x * (1 + δ x (y * z)) * Cq
        - a₀ x * a₀ y * a₀ z * h12 + a₀ x * a₀ y * a₀ z * h34
    rw [hP.mul_right_eq_zero, sub_eq_zero] at key
    exact key
  set F : C → B := fun x => ∑ z, δ x z with hFeq
  have hF : ∀ x y, (Fintype.card C : B) * δ x y + F (x * y) = F y + F x := by
    intro x y
    have hs := Finset.sum_congr rfl (fun z (_ : z ∈ Finset.univ) => hco x y z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hs
    have hre : ∑ z, δ x (y * z) = ∑ z, δ x z :=
      Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun z => rfl)
    rw [hre] at hs
    simpa [hFeq] using hs
  set ν : B := ↑hN.unit⁻¹ with hνeq
  have hνN : ν * (Fintype.card C : B) = 1 := hN.val_inv_mul
  set η : C → B := fun x => ν * F x with hηeq
  have hηI : ∀ x, η x ∈ I := fun x => I.mul_mem_left _ (I.sum_mem fun z _ => hδI x z)
  have hsum : ∀ x y, δ x y = η x + η y - η (x * y) := by
    intro x y
    simp only [hηeq]
    linear_combination ν * hF x y - δ x y * hνN
  refine ⟨fun x => a₀ x * (1 + η x), fun x => ?_, fun x y => ?_⟩
  · have h0 : Ideal.Quotient.mk I (η x) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hηI x)
    simp [ha₀, h0]
  · have h1 := mul_eq_zero_of_mem_of_sq_eq_bot hI (hδI x y) (hηI (x * y))
    have h2 := mul_eq_zero_of_mem_of_sq_eq_bot hI (hηI x) (hηI y)
    linear_combination (1 + η (x * y)) * hδ x y + a₀ x * a₀ y * (hsum x y + h1 - h2)
end GlobalTheory.CocycleSplit
