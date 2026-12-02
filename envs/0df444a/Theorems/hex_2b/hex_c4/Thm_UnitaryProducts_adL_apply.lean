-- Prove2me | Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
-- name    : UnitaryProducts.adL_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:47.767928+00:00
-- url     : https://prove2.me/theorems/2bc4b428-b72c-5c18-aafa-8ede341dc8b7
-- title:
--   Unitary Products: ad L apply
-- statement:
--   The adjoint map acts by the commutator, as in the commutator definition before Lemma A.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L69-L69
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L69-L69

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

theorem UnitaryProducts.adL_apply (H E : 𝕄) : adL H E = H * E - E * H := by sorry
