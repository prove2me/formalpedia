-- Prove2me | solution 1 for Hadamard.General.canonicalProductZeroSetMultiplicityRank_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:51:52.537804+00:00
-- url     : https://prove2.me/submissions/5a6fc213-7ebc-4233-83ef-e1dde9934285

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_b7.hex_b9.Thm_Hadamard_General_summable_inv_norm_pow_zWithMultiplicity
import Theorems.hex_63.hex_52.Thm_Hadamard_OrderOne_tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow
import Theorems.hex_a0.hex_eb.Thm_Hadamard_weierstrass_E_at_one


set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    canonicalProductZeroSetMultiplicityRank Z p s = 0 ↔
      ∃ ρ : Z.Zero, s = Z.z ρ := by
  classical
  let _ := h_inj
  have hz0 : ∀ i : Z.ZeroWithMultiplicity, Z.zWithMultiplicity i ≠ 0 := fun i =>
    h_z_ne_zero i.1
  have hsum' :
      Summable (fun i : Z.ZeroWithMultiplicity =>
        (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1)) :=
    summable_inv_norm_pow_zWithMultiplicity (f := f) (Z := Z) (p := p) hsum
  constructor
  · -- Forward: if the product is 0, then some factor is 0, so `s = Z.z ρ` for some `ρ`.
    intro hP
    by_contra hne
    push Not at hne
    -- If `s ≠ Z.z ρ` for all `ρ`, then `s ≠ Z.zWithMultiplicity i` for all sigma `i`.
    have hx : ∀ i : Z.ZeroWithMultiplicity, s ≠ Z.zWithMultiplicity i := by
      intro i hs
      exact hne i.1 hs
    have hne_prod :
        (∏' i : Z.ZeroWithMultiplicity,
            weierstrass_E p (s / Z.zWithMultiplicity i)) ≠ 0 :=
      Hadamard.OrderOne.tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow
        (z := Z.zWithMultiplicity) (p := p) hz0 hsum' s hx
    exact hne_prod hP
  · -- Backward: if `s = Z.z ρ₀` for some `ρ₀`, the factor at any `i` with `i.1 = ρ₀`
    -- is `E_p(Z.z ρ₀ / Z.z ρ₀) = E_p(1) = 0`, so the tprod is 0.
    rintro ⟨ρ₀, rfl⟩
    -- Need `Z.mult ρ₀ > 0` to have at least one such `i` in `Fin (Z.mult ρ₀)`.
    have hmult_pos : 0 < Z.mult ρ₀ := Z.mult_pos ρ₀
    -- Pick the 0-th repetition.
    let i₀ : Z.ZeroWithMultiplicity := ⟨ρ₀, ⟨0, hmult_pos⟩⟩
    have hi0_eq : Z.zWithMultiplicity i₀ = Z.z ρ₀ := rfl
    have hE_zero :
        weierstrass_E p (Z.z ρ₀ / Z.zWithMultiplicity i₀) = 0 := by
      rw [hi0_eq]
      rw [div_self (h_z_ne_zero ρ₀)]
      exact weierstrass_E_at_one p
    -- A tprod with a zero factor is zero.
    have hex :
        ∃ i : Z.ZeroWithMultiplicity,
          weierstrass_E p (Z.z ρ₀ / Z.zWithMultiplicity i) = 0 := ⟨i₀, hE_zero⟩
    exact tprod_of_exists_eq_zero hex
end Hadamard.General
