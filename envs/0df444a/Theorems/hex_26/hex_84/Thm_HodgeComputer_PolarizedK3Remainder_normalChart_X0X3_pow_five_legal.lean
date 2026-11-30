-- Prove2me | Theorems.hex_26.hex_84.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0X3_pow_five_legal
-- name    : HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_legal
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T08:44:06.07021+00:00
-- url     : https://prove2.me/theorems/2684b20a-09cd-41a1-84ea-2e9c3548e655
-- title:
--   Legality of the even NormalChart denominator $(X_0 X_3)^5$
-- statement:
--   Let $F$ be the polarized-k3-remainder sextic and set
--   $$S=(X_0 X_3)^5.$$
--   Prove that $S$ is a legal degree-ten NormalChart denominator: $S\neq 0$, $S$ is homogeneous of degree $10$, and $\gcd(F,S)=1$ in the UFD sense ($\mathrm{IsRelPrime}$). This is the block-swap–even / K4$\otimes$K4-motivated alternative to the coordinate-power ansatz $X_0^{10}$ (discussion \#115).
-- source:
--   polarized-k3-remainder discussion #115 even/K4⊗K4 denominator; CycleQ2 legality template; NormalChart degree-ten cut

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
set_option autoImplicit false
open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

theorem HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_legal :
    let S : AmbientPoly n :=
      ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6))) ^ (5 : ℕ)
    S ≠ 0 ∧ S.IsHomogeneous 10 ∧ IsRelPrime F S := by sorry
