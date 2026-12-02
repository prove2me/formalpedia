-- Prove2me | Theorems.hex_21.hex_60.Thm_UnitaryProducts_mulR_apply
-- name    : UnitaryProducts.mulR_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:51.062154+00:00
-- url     : https://prove2.me/theorems/2160325d-151e-5afe-816b-7f17d8a0c99d
-- title:
--   Unitary Products: mul R apply
-- statement:
--   The Unitary Products construction uses the mul R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L114-L114
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L114-L114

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

theorem UnitaryProducts.mulR_apply (X E : 𝕄) : mulR X E = E * X := by sorry
