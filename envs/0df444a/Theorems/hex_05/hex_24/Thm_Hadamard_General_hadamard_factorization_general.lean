-- Prove2me | Theorems.hex_05.hex_24.Thm_Hadamard_General_hadamard_factorization_general
-- name    : Hadamard.General.hadamard_factorization_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:47:55.273354+00:00
-- url     : https://prove2.me/theorems/05249a81-7f7f-4529-af8d-21ca1f504a31
-- title:
--   General: hadamard factorization general
-- statement:
--   **Hadamard Factorization Theorem (general finite order, multiplicity-aware).**
--
--   Let `f : ℂ → ℂ` be an entire function of finite order `λ ≥ 0`. Let
--   `p := ⌊λ⌋` and let `Z` enumerate the non-zero zeros of `f` with their
--   multiplicities. Let `m := analyticOrderNatAt f 0` be the multiplicity of
--   the zero of `f` at the origin. Then there exists a polynomial `g` of
--   degree `≤ p` such that
--   ```
--   f(z) = z^m · Complex.exp (g.eval z) · ∏' i : Z.ZeroWithMultiplicity,
--             Hadamard.weierstrass_E p (z / Z.zWithMultiplicity i)
--   ```
--   for all `z : ℂ`.
--
--   **Conway reference.** Chapter XI, Theorem 3.4 (page 289, PNG
--   `p289_pdf300.png`). This is the multiplicity-aware, any-finite-order form
--   of Hadamard's factorization theorem. The classical statement in Conway
--   uses an enumeration `{aₙ}` of zeros counted with multiplicity; we
--   equivalently use a `ZeroSetMultiplicity` which bundles the distinct
--   indexing plus the multiplicity function.
--
--   **Proof path.** Borel–Carathéodory + growth bounds + Cauchy's estimate.
--   Does not use Poisson–Jensen.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L3282-L3335
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L3282-L3335

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General

theorem Hadamard.General.hadamard_factorization_general
    (f : ℂ → ℂ)
    (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ) :
    ∃ (g : Polynomial ℂ),
      g.natDegree ≤ Nat.floor lam ∧
      ∀ z : ℂ,
        f z = Complex.exp (g.eval z) *
              canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z := by sorry
