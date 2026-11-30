-- Prove2me | solution 1 for Hadamard.General.multipliable_pow_weierstrass_E_div_of_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:37.60507+00:00
-- url     : https://prove2.me/submissions/eeb5abd8-6dc4-4faa-be1e-4be2cc5c8ecd

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_b2.hex_f5.Thm_Hadamard_General_multipliable_pow_weierstrass_E_div_generic

set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    Multipliable
      (fun ρ : Z.Zero => weierstrass_E p (s / Z.z ρ) ^ Z.mult ρ) :=
  multipliable_pow_weierstrass_E_div_generic
    (z := Z.z) (m := Z.mult) (p := p) h_z_ne_zero hsum s
end Hadamard.General
