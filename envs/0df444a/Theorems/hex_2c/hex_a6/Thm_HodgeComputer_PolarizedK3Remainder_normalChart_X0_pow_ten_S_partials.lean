-- Prove2me | Theorems.hex_2c.hex_a6.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0_pow_ten_S_partials
-- name    : HodgeComputer.PolarizedK3Remainder.normalChart_X0_pow_ten_S_partials
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T09:08:52.17055+00:00
-- url     : https://prove2.me/theorems/2ca6c590-8f34-59a1-a554-48843fcc3322
-- title:
--   Vanishing of positive-index partials of $X_0^{10}$
-- statement:
--   Let $S=X_0^{10}$ in the six-variable ambient ring of the polarized-k3-remainder instance. Prove that the partial derivatives of $S$ in the positive chart directions vanish,
--   $$\partial_{j+1}S=0\qquad(j=0,\ldots,4),$$
--   while the normal derivative is the monomial multiple
--   $$\partial_0 S=10\,X_0^9.$$
--   This is the first Alpöge-style lift for the fixed-denominator $E_2$ system.
-- source:
--   NormalChart.residue expansion; Alpöge iterated-lift wormhole; polarized-k3-remainder X0^10

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.PolarizedK3Remainder.n
open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

theorem HodgeComputer.PolarizedK3Remainder.normalChart_X0_pow_ten_S_partials :
    let S : AmbientPoly n := (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (10 : ℕ)
    (∀ j : Fin 5, pderiv (j.succ) S = 0) ∧
      pderiv (0 : Fin 6) S =
        C (10 : ℂ) * (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (9 : ℕ) := by sorry
