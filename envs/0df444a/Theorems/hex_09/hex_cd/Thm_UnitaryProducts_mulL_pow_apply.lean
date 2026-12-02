-- Prove2me | Theorems.hex_09.hex_cd.Thm_UnitaryProducts_mulL_pow_apply
-- name    : UnitaryProducts.mulL_pow_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:07.131371+00:00
-- url     : https://prove2.me/theorems/09cda2b4-1a56-564b-a26b-f1b87ab94a4f
-- title:
--   Unitary Products: mul L pow apply
-- statement:
--   The Unitary Products construction uses the mul L pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L116-L120
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L116-L120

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

theorem UnitaryProducts.mulL_pow_apply (X : 𝕄) (n : ℕ) : ∀ E : 𝕄, (mulL X ^ n) E = X ^ n * E := by sorry
