-- Prove2me | Theorems.hex_1c.hex_b7.Thm_UnitaryProducts_Paper_hull_windowProj_eq_bandProj
-- name    : UnitaryProducts.Paper.hull_windowProj_eq_bandProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:22:26.910927+00:00
-- url     : https://prove2.me/theorems/1cb70699-3702-51c9-af50-0b11cfcdd53f
-- title:
--   Paper: hull window Proj eq band Proj
-- statement:
--   The projectors of the unnumbered endpoint-transfer estimate at one endpoint are spectral
--   projectors of intervals. Let `S` be
--   a band of $A$ with convex hull $I=[a,b]$, where $a$ and $b$ are its least and largest eigenvalues,
--   and let $D$ be Hermitian with $\varepsilon=\|A-D\|<\Gamma/2$. Then $P_I(A)$ projects onto the
--   eigenvectors with indices in `S`, and so does $P_J(D)$ for the closed $\varepsilon$-neighborhood
--   $J=[a-\varepsilon,b+\varepsilon]$ of $I$. Both intervals are windows about $m=(a+b)/2$, of
--   radii $r=(b-a)/2$ and $r+\varepsilon$.
--
--   The proof is the paper's: the exact gap is an eigenvalue-free collar of width $\Gamma$ around $I$
--   (`hasGap_of_exact_distance`), and Weyl's inequality moves each ordered eigenvalue by at most
--   $\varepsilon$, so the eigenvalues of $D$ with indices in `S` lie in $J$ and the others at distance
--   at least $\Gamma-\varepsilon>\varepsilon$ from $I$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/BandTransfer.lean#L149-L172
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/BandTransfer.lean#L149-L172

module
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.hull_windowProj_eq_bandProj {A D : 𝕄} (hA : A.IsHermitian) (hD : D.IsHermitian)
    {S : Finset (Fin d)} (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    UnitaryProducts.windowProj ((S.inf' hS.1 hA.eigenvalues + S.sup' hS.1 hA.eigenvalues) / 2)
        ((S.sup' hS.1 hA.eigenvalues - S.inf' hS.1 hA.eigenvalues) / 2) A = bandProj S A ∧
      UnitaryProducts.windowProj ((S.inf' hS.1 hA.eigenvalues + S.sup' hS.1 hA.eigenvalues) / 2)
        ((S.sup' hS.1 hA.eigenvalues - S.inf' hS.1 hA.eigenvalues) / 2 + ‖A - D‖) D =
          bandProj S D := by sorry
