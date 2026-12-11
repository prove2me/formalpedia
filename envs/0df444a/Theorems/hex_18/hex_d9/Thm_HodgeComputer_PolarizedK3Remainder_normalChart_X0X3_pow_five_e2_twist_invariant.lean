-- Prove2me | Theorems.hex_18.hex_d9.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0X3_pow_five_e2_twist_invariant
-- name    : HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_e2_twist_invariant
-- status  : Open
-- author  : @karlmpac
-- created : 2026-12-11T12:36:01.528606+00:00
-- url     : https://prove2.me/theorems/18d957c8-b6c6-556b-b987-a4cba2879130
-- title:
--   Twist-invariant normal-chart E2 equation at $S = (X_0X_3)^5$ for the polarized K3 remainder
-- statement:
--   Let $F$ be the sextic of the polarized K3 remainder instance, $A = X_0X_1X_2Y_0Y_1Y_2$ its source, and let $S = (X_0Y_0)^5$ be the fixed eighth-order pole factor (the fifth power of the monomial $X_0X_3 = X_0Y_0$ in the ambient coordinates $X_0,\dots,X_5 = X_0,X_1,X_2,Y_0,Y_1,Y_2$). The second normalized chart equation asks for homogeneous degree-11 vector-field components $W = (W_0,\dots,W_4)$ and a remainder $Q$ with
--
--   $$\operatorname{residue}(W) \;=\; S^2\big(P\,\partial_0 A - A\,\partial_0 P\big) + \sum_{j=0}^{4} \Big[ P^2 S\,\partial_{j+1} W_j - PS\,\partial_{j+1}F\,\partial_0 W_j + \big(\partial_{j+1}F\,(S\,\partial_0 P + P\,\partial_0 S) - P\,(S\,\partial_{j+1}P + P\,\partial_{j+1}S)\big) W_j \Big] \;=\; F \cdot Q,$$
--
--   where $P = \partial_0 F$. Because $F$ is invariant under the block-swap involution $\sigma$ ($X \mapsto X$, $Y \mapsto -Y$) while $A$ and $S$ are anti-invariant, the residue is $\sigma$-anti-equivariant up to the twist $W_j \mapsto \varepsilon_{j+1}\,\sigma(W_j)$ with the sign character $\varepsilon$ of the definition `HodgeComputerPolarizedK3RemainderSymmetry`. This problem asks for a **twist-invariant** solution: each component $W_j$ must additionally satisfy the $\sigma$-parity constraint
--
--   $$\sigma(W_j) \;=\; \varepsilon_{j+1}\, W_j \qquad (\varepsilon = +1 \text{ along } X_1, X_2; \; \varepsilon = -1 \text{ along } Y_0, Y_1, Y_2),$$
--
--   i.e. $W_0, W_1$ are $\sigma$-even and $W_2, W_3, W_4$ are $\sigma$-odd, and the quotient $Q$ is then automatically $\sigma$-odd. By the symmetrization theorem of `HodgeComputerPolarizedK3RemainderSymmetry` (average $W$ with its twist), this problem is equivalent to the unrestricted one (`normalChart_X0X3_pow_five_e2`): every solution of the unrestricted problem yields a twist-invariant solution and vice versa. The constraint halves the unknown count: each of the five degree-11 components is confined to a single $\sigma$-parity class, $5 \cdot 2184$ instead of $5 \cdot 4368$ coefficients, and the image lives in the $\sigma$-odd part of degree 30.
-- source:
--   hodge-computer/sextics, instance polarized-k3-remainder (data/polarized-k3-remainder/instance.rec); block-swap reduction step of normalChart_X0X3_pow_five_e2, https://github.com/hodge-computer/sextics

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_a2.hex_d8.Def_HodgeComputerPolarizedK3RemainderSymmetry
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate

set_option autoImplicit false
open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

theorem HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_e2_twist_invariant :
    let S : AmbientPoly n :=
      ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6))) ^ (5 : ℕ)
    ∃ (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (∀ j, (W j).IsHomogeneous 11) ∧
      (∀ j, HodgeComputer.PolarizedK3Remainder.Symmetry.sig (W j)
        = MvPolynomial.C (HodgeComputer.PolarizedK3Remainder.Symmetry.eps (j.succ)) * W j) ∧
      NormalChart.residue F A S W = F * Q := by sorry
