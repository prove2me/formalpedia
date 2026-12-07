-- Prove2me | solution 1 for WeilConjectures.Etale.isUnit_det_pairMatrix
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.716757+00:00
-- url     : https://prove2.me/submissions/2eed5ffb-4357-476f-8239-fed408354f66

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_3c.hex_ca.Def_WeilConjectures_Etale_PairingMatrix
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
set_option autoImplicit false

section

noncomputable section

open scoped BigOperators

namespace WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} {A : Type*} [AddCommGroup A]
  (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))


lemma _root_.WeilConjectures.Etale.addHom_tateEquiv_symm (ν : ℕ) (g : WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
    (v : Fin r → ZMod (ℓ ^ (ν + 1))) :
    g ((WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm v) = ∑ i, v i * g (WeilConjectures.Etale.tb hdiv hcard ν i) := by
  rw [WeilConjectures.Etale.tateEquiv_symm_apply, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (g.toZModLinearMap (ℓ ^ (ν + 1))).map_smul (v i) _

variable (β : ∀ ν : ℕ, WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
  (hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))

lemma _root_.WeilConjectures.Etale.map_pairMatrix_apply (ν : ℕ) (i j : Fin r) :
    (WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).map (PadicInt.toZModPow (ν + 1)) i j =
      β ν (WeilConjectures.Etale.tb hdiv hcard ν i) (WeilConjectures.Etale.tb hdiv hcard ν j) :=
  WeilConjectures.Etale.toZModPow_padicLimit _ _ ν


theorem _root_.WeilConjectures.Etale.pair_eq_dotProduct (ν : ℕ) (x y : WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) :
    β ν x y = WeilConjectures.Etale.tateEquiv hdiv hcard ν x ⬝ᵥ
      ((WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).map (PadicInt.toZModPow (ν + 1))).mulVec
        (WeilConjectures.Etale.tateEquiv hdiv hcard ν y) := by
  obtain ⟨v, rfl⟩ := (WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm.surjective x
  obtain ⟨w, rfl⟩ := (WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm.surjective y
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    WeilConjectures.Etale.addHom_tateEquiv_symm hdiv hcard ν (β ν ((WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm v)) w]
  have h := fun j ↦ WeilConjectures.Etale.addHom_tateEquiv_symm hdiv hcard ν ((β ν).flip (WeilConjectures.Etale.tb hdiv hcard ν j)) v
  simp only [AddMonoidHom.flip_apply] at h
  simp only [h, dotProduct, Matrix.mulVec, WeilConjectures.Etale.map_pairMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem _root_.solution
    (hnd : ∀ ν (x : WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))), (∀ y, β ν x y = 0) → x = 0) :
    IsUnit (WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).det := by
  set f := PadicInt.toZModPow (p := ℓ) (0 + 1)
  set B0 := (WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).map f
  have hinj : Function.Injective B0.transpose.mulVec := by
    change Function.Injective (Matrix.mulVecLin B0.transpose)
    rw [injective_iff_map_eq_zero]
    intro v hv
    set x := (WeilConjectures.Etale.tateEquiv hdiv hcard 0).symm v
    have hx : x = 0 := hnd 0 x fun y ↦ by
      rw [WeilConjectures.Etale.pair_eq_dotProduct hdiv hcard β hβ, AddEquiv.apply_symm_apply, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      change (Matrix.mulVecLin B0.transpose) v ⬝ᵥ _ = 0
      rw [hv, zero_dotProduct]
    rw [← (WeilConjectures.Etale.tateEquiv hdiv hcard 0).apply_symm_apply v]
    change WeilConjectures.Etale.tateEquiv hdiv hcard 0 x = 0
    rw [hx, map_zero]
  have hunit : IsUnit B0.det := by
    rw [← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    exact Finite.injective_iff_surjective.1 hinj
  have hdet : f (WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).det = B0.det := RingHom.map_det f _
  rw [← hdet] at hunit
  by_contra h
  have hmem : (WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).det ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := h
  rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (ℓ : ℤ_[ℓ]), ← PadicInt.ker_toZModPow] at hmem
  rw [RingHom.mem_ker.1 hmem] at hunit
  have : Nontrivial (ZMod (ℓ ^ (0 + 1))) := ZMod.nontrivial_iff.2 (by
    rw [zero_add, pow_one]; exact (Fact.out : ℓ.Prime).ne_one)
  exact not_isUnit_zero hunit

end WeilConjectures.Etale

end

end
