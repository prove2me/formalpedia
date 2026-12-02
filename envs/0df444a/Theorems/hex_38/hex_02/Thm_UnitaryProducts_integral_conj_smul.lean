-- Prove2me | Theorems.hex_38.hex_02.Thm_UnitaryProducts_integral_conj_smul
-- name    : UnitaryProducts.integral_conj_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:52.374342+00:00
-- url     : https://prove2.me/theorems/3802cdb6-343a-51be-b0d0-d34523dfb41d
-- title:
--   Unitary Products: integral conj smul
-- statement:
--   **The moments of the conjugation.**  `∫₀¹ τ^p e^{iτH} E e^{-iτH} dτ = ∑ (i·ad_H)ⁿ
--   E/(n!(n+p+1))`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L228-L265
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L228-L265

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.integral_conj_smul [NeZero d] (H E : 𝕄) (p : ℕ) :
    (∫ τ in (0 : ℝ)..1, ((τ : ℂ) ^ p) • (evol H (-τ) * E * evol H τ))
      = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ * ((n : ℂ) + p + 1)⁻¹) • (((I • adL H) ^ n) E) := by sorry
