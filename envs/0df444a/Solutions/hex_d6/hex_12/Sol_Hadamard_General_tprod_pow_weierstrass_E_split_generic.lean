-- Prove2me | solution 1 for Hadamard.General.tprod_pow_weierstrass_E_split_generic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:25.71186+00:00
-- url     : https://prove2.me/submissions/7aec6208-d3ae-4c9b-aae8-6451967dcbb6

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_36.hex_07.Thm_Hadamard_General_tprod_sigma_weierstrass_E_eq_tprod_pow_generic
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_46.hex_74.Thm_Hadamard_OrderOne_multipliable_weierstrass_E_of_summable_inv_norm_pow
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open scoped BigOperators
open Complex Real Filter Topology
namespace Hadamard
namespace General
private lemma summable_sigma_inv_norm_pow_generic
    {ι : Type 0} {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1))) :
    Summable (fun j : Σ i : ι, Fin (m i) => (1 : ℝ) / ‖z j.1‖ ^ (p + 1)) := by
  classical
  have hnonneg : ∀ j : Σ i : ι, Fin (m i),
      0 ≤ (1 : ℝ) / ‖z j.1‖ ^ (p + 1) := fun j => by positivity
  refine (summable_sigma_of_nonneg hnonneg).2 ?_
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  refine hsum.congr (fun i => ?_)
  have heq :
      (fun b : Fin (m i) =>
          (1 : ℝ) / ‖z (⟨i, b⟩ : Σ i : ι, Fin (m i)).1‖ ^ (p + 1))
        = (fun _ : Fin (m i) => (1 : ℝ) / ‖z i‖ ^ (p + 1)) := by
    funext b; rfl
  rw [tsum_fintype, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]
end General
end Hadamard
set_option linter.style.longFile 3400
end

set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (b : ι) (s : ℂ) :
    (∏' i : ι, weierstrass_E p (s / z i) ^ m i) =
      weierstrass_E p (s / z b) ^ m b *
        (∏' i : {i : ι // i ≠ b}, weierstrass_E p (s / z i.val) ^ m i.val) := by
  classical
  let f : ι → ℂ := fun i => weierstrass_E p (s / z i)
  let g : (Σ i : ι, Fin (m i)) → ℂ := fun j => f j.1
  let e := sigmaFiberSplitEquiv (m := m) b
  have hz0_sigma : ∀ j : Σ i : ι, Fin (m i), z j.1 ≠ 0 := fun j => hz0 j.1
  have hsum_sigma :=
    summable_sigma_inv_norm_pow_generic (z := z) (m := m) (p := p) hsum
  have hmul_sigma : Multipliable g :=
    Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
      (z := fun j : Σ i : ι, Fin (m i) => z j.1) (p := p) hz0_sigma hsum_sigma s
  have hmul_inner :
      ∀ i : ι, Multipliable
        (fun k : Fin (m i) =>
          weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1)) :=
    fun _ => Multipliable.of_finite
  have hsigma_eq :
      (∏' j : Σ i : ι, Fin (m i), g j) =
        ∏' i : ι, weierstrass_E p (s / z i) ^ m i := by
    simpa [f, g] using
      (tprod_sigma_weierstrass_E_eq_tprod_pow_generic
        (z := z) (m := m) (p := p) hz0 hsum s)
  let h : Fin (m b) ⊕ (Σ i : {i : ι // i ≠ b}, Fin (m i.val)) → ℂ :=
    fun x => g (e.symm x)
  have hequiv : (∏' j, g j) = ∏' x, h x := (Equiv.tprod_eq e.symm g).symm
  have hmul_left : Multipliable (h ∘ Sum.inl) := Multipliable.of_finite
  have hsum_sub :
      Summable (fun i : {i : ι // i ≠ b} =>
        (m i.val : ℝ) / ‖z i.val‖ ^ (p + 1)) :=
    hsum.comp_injective Subtype.val_injective
  have hcompl_summable :
      Summable (fun j : Σ i : {i : ι // i ≠ b}, Fin (m i.val) =>
        (1 : ℝ) / ‖z j.1.val‖ ^ (p + 1)) := by
    exact summable_sigma_inv_norm_pow_generic
      (z := fun i : {i : ι // i ≠ b} => z i.val)
      (m := fun i : {i : ι // i ≠ b} => m i.val) (p := p) hsum_sub
  have hmul_right_sigma :
      Multipliable (fun j : Σ i : {i : ι // i ≠ b}, Fin (m i.val) =>
        weierstrass_E p (s / z j.1.val)) :=
    Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
      (z := fun j : Σ i : {i : ι // i ≠ b}, Fin (m i.val) => z j.1.val)
      (p := p) (fun j => hz0 j.1.val) hcompl_summable s
  have hright_eq :
      (h ∘ Sum.inr) =
        (fun j : Σ i : {i : ι // i ≠ b}, Fin (m i.val) =>
          weierstrass_E p (s / z j.1.val)) := by
    funext ⟨⟨i, hi⟩, k⟩; rfl
  have hmul_right : Multipliable (h ∘ Sum.inr) := by rw [hright_eq]; exact hmul_right_sigma
  have hsplit := Multipliable.tprod_sum hmul_left hmul_right
  have hleft_eq : (∏' k, h (Sum.inl k)) = weierstrass_E p (s / z b) ^ m b := by
    have : (fun k : Fin (m b) => h (Sum.inl k)) =
        (fun _ : Fin (m b) => weierstrass_E p (s / z b)) := by funext; rfl
    rw [this, tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hright_val :
      (∏' j, h (Sum.inr j)) =
        ∏' i : {i : ι // i ≠ b}, weierstrass_E p (s / z i.val) ^ m i.val := by
    rw [show (∏' j, h (Sum.inr j)) = ∏' j, (h ∘ Sum.inr) j from rfl, hright_eq]
    simpa using
      (tprod_sigma_weierstrass_E_eq_tprod_pow_generic
        (z := fun i : {i : ι // i ≠ b} => z i.val)
        (m := fun i : {i : ι // i ≠ b} => m i.val)
        (p := p)
        (fun i => hz0 i.val)
        hsum_sub
        s)
  rw [← hsigma_eq, hequiv, hsplit, hleft_eq, hright_val]
end Hadamard.General
