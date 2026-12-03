-- Prove2me | solution 1 for UpperTheory.charpoly_smul_separable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:59:10.669452+00:00
-- url     : https://prove2.me/submissions/57219d52-8c0f-4c99-baa6-4961dcd01461

import Mathlib
import Definitions.hex_fd.hex_c1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharpolySmul
import Definitions.hex_14.hex_42.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_CharpolySmulSeparable
import Theorems.hex_99.hex_7c.Thm_UpperTheory_charpoly_smul_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory
namespace UpperTheory
theorem _root_.solution :
    ∀ (k : Type) [Field k] (n : ℕ) (c : k), c ≠ 0 → ∀ M : Matrix (Fin n) (Fin n) k, M.charpoly.Separable → (c • M).charpoly.Separable := by
  intro k _ n c hc M h
  have hcc : (C c : k[X]) * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  rw [charpoly_smul_alt M hc]
  have hcomp : (M.charpoly.comp (C c⁻¹ * X)).Separable := by
    obtain ⟨a, b, hab⟩ := h
    refine ⟨a.comp (C c⁻¹ * X), b.comp (C c⁻¹ * X) * C c, ?_⟩
    have h1 := congrArg (fun p : k[X] => p.comp (C c⁻¹ * X)) hab
    simp only [add_comp, mul_comp, one_comp] at h1
    rw [derivative_comp, ← h1]
    simp only [derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one]
    linear_combination ((b.comp (C c⁻¹ * X)) * (derivative M.charpoly).comp (C c⁻¹ * X)) * hcc
  have hu : IsUnit (C (c ^ Fintype.card (Fin n)) : k[X]) :=
    isUnit_C.2 (pow_ne_zero _ hc).isUnit
  rw [Polynomial.Separable, derivative_mul, derivative_C, zero_mul, zero_add]
  exact (isCoprime_mul_unit_left hu _ _).2 hcomp
end UpperTheory
