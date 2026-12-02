-- Prove2me | Theorems.hex_14.hex_06.Thm_UnitaryProducts_phiSeries_adL_apply
-- name    : UnitaryProducts.phiSeries_adL_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:16:38.937258+00:00
-- url     : https://prove2.me/theorems/14064f44-3281-549a-8f44-7bbb2d349ab0
-- title:
--   Unitary Products: phi Series ad L apply
-- statement:
--   **The averaging operator is the series `Φ`.**  `Φ(i·ad_H) E = ∫₀¹ e^{iτH} E e^{-iτH} dτ`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L273-L283
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L273-L283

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

theorem UnitaryProducts.phiSeries_adL_apply [NeZero d] (H E : 𝕄) :
    phiSeries (I • adL H) E = ∫ τ in (0 : ℝ)..1, evol H (-τ) * E * evol H τ := by sorry
