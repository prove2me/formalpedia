-- Prove2me | Theorems.hex_37.hex_a7.Thm_UnitaryProducts_summable_norm_exp_smul
-- name    : UnitaryProducts.summable_norm_exp_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:37.441373+00:00
-- url     : https://prove2.me/theorems/37a71b47-bdaa-5eb6-8038-f679cbd8da84
-- title:
--   Unitary Products: summable norm exp smul
-- statement:
--   The Unitary Products construction uses the summable norm exp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L165-L167
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L165-L167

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

theorem UnitaryProducts.summable_norm_exp_smul (X : 𝕄) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖((Nat.factorial n : ℂ)⁻¹ * z ^ n) • X ^ n‖) := by sorry
