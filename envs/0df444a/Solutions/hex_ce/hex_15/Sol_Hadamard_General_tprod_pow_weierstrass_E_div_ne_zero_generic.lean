-- Prove2me | solution 1 for Hadamard.General.tprod_pow_weierstrass_E_div_ne_zero_generic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:20.874611+00:00
-- url     : https://prove2.me/submissions/4586b123-3693-4d99-b243-624521b982c9

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_36.hex_07.Thm_Hadamard_General_tprod_sigma_weierstrass_E_eq_tprod_pow_generic
import Theorems.hex_63.hex_52.Thm_Hadamard_OrderOne_tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow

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
    (x : ℂ) (hx : ∀ i : ι, x ≠ z i) :
    (∏' i : ι, weierstrass_E p (x / z i) ^ m i) ≠ 0 := by
  classical
  have hz0_sigma : ∀ j : Σ i : ι, Fin (m i), z j.1 ≠ 0 := fun j => hz0 j.1
  have hsum_sigma := summable_sigma_inv_norm_pow_generic (z := z) (m := m) (p := p) hsum
  have hxsigma : ∀ j : Σ i : ι, Fin (m i), x ≠ z j.1 := fun j => hx j.1
  have hne_sigma :
      (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (x / z j.1)) ≠ 0 :=
    Hadamard.OrderOne.tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow
      (z := fun j : Σ i : ι, Fin (m i) => z j.1) (p := p) hz0_sigma hsum_sigma x hxsigma
  have hconv :
      (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (x / z j.1)) =
        ∏' i : ι, weierstrass_E p (x / z i) ^ m i :=
    tprod_sigma_weierstrass_E_eq_tprod_pow_generic
      (z := z) (m := m) (p := p) hz0 hsum x
  rw [hconv] at hne_sigma
  exact hne_sigma
end Hadamard.General
