-- Prove2me | Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
-- name    : UnitaryProducts.isLeast_spectralBottom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:05:52.957729+00:00
-- url     : https://prove2.me/theorems/044fb2e9-63d0-580d-9df0-4bd726ea2fd9
-- title:
--   Unitary Products: is Least spectral Bottom
-- statement:
--   For Hermitian $A$, `spectralBottom A` is the least point of the real spectrum: the spectrum of
--   $\|A\| - A$ lies in $[0, \|\,\|A\| - A\|]$ and contains its top end.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean#L49-L88
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean#L49-L88

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.isLeast_spectralBottom [NeZero d] {A : 𝕄} (hA : A.IsHermitian) :
    IsLeast (spectrum ℝ A) (spectralBottom A) := by sorry
