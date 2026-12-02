-- Prove2me | Theorems.hex_38.hex_1f.Thm_UnitaryProducts_Corrector_frameBound_frameLip_pi
-- name    : UnitaryProducts.Corrector.frameBound_frameLip_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:21:56.592244+00:00
-- url     : https://prove2.me/theorems/381fca0d-5dac-5f31-a297-6249428b5bd9
-- title:
--   Corrector: frame Bound frame Lip pi
-- statement:
--   $\mathcal N(\pi)=1/\pi^2$ and $2\mathcal N'(\pi)=1/(2\pi)-4/\pi^3$, which enter the
--   coefficients of Theorem A.
--
--   Reading the statement against the paper:
--   * `frameBound` and `frameLip` are $\mathcal N$ and $\mathcal N'$ on $[0,2\pi)$
--     (`paper_series_eq`); $\pi$ lies inside the disc of convergence, so neither `tsum` is a junk
--     value.
--
--   The proof follows the paper's: evaluate the closed form
--   $\mathcal N(x)=(1-(x/2)\cot(x/2))/x^2$ at $\pi$, where $\cot(\pi/2)=0$; for the derivative,
--   differentiate the closed form near $\pi$ and identify the derivative with `frameLip`
--   (`hasDerivAt_frameMult`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointConstants.lean#L38-L60
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointConstants.lean#L38-L60

module
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
set_option autoImplicit true
@[expose] public section
public section
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.frameBound_frameLip_pi :
    frameBound π=1/π^2 ∧ 2*frameLip π=1/(2*π)-4/π^3 := by sorry
