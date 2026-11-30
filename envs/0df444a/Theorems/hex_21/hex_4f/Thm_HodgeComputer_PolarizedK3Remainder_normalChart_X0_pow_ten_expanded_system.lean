-- Prove2me | Theorems.hex_21.hex_4f.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0_pow_ten_expanded_system
-- name    : HodgeComputer.PolarizedK3Remainder.normalChart_X0_pow_ten_expanded_system
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T09:08:56.210974+00:00
-- url     : https://prove2.me/theorems/214f5cf2-aa84-4c71-a10a-7c5bbae7511f
-- title:
--   Expanded Koszul linear system at $X_0^{10}$ after killing $\partial_{j+1}S$
-- statement:
--   Let $F$ and $A$ be the polarized-k3-remainder instance, $S=X_0^{10}$, $P=\partial_0 F$, and $K=P\partial_0 A-A\partial_0 P$. Prove existence of homogeneous degree-$11$ numerators $W_j$ and a quotient $Q$ such that
--   $$S^2 K+\sum_{j}\Bigl(P^2 S\,\partial_{j+1}W_j-PS(\partial_{j+1}F)\partial_0 W_j+\bigl((\partial_{j+1}F)(S\partial_0 P+P\partial_0 S)-PS\,\partial_{j+1}P\bigr)W_j\Bigr)=FQ.$$
--   This is the $\partial_{j+1}S=0$ expansion of the NormalChart residue / divergence-numerator $E_2$ equation (Alpöge lift 2), distinct from the unexpanded residue statement.
-- source:
--   NormalChart.residue with S=X0^10 and ∂_{j+1}S=0; Alpöge lift 2; docs/05-computation.md §5.2–5.3

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.PolarizedK3Remainder.n
open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial
open scoped BigOperators

theorem HodgeComputer.PolarizedK3Remainder.normalChart_X0_pow_ten_expanded_system :
    let S : AmbientPoly n := (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (10 : ℕ)
    let P : AmbientPoly n := pderiv (0 : Fin 6) F
    let K : AmbientPoly n := P * pderiv (0 : Fin 6) A - A * pderiv (0 : Fin 6) P
    ∃ (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (∀ j, (W j).IsHomogeneous 11) ∧
      S ^ 2 * K +
        ∑ j : Fin 5,
          (P ^ 2 * S * pderiv j.succ (W j) -
            P * S * pderiv j.succ F * pderiv (0 : Fin 6) (W j) +
            (pderiv j.succ F * (S * pderiv (0 : Fin 6) P + P * pderiv (0 : Fin 6) S) -
              P * S * pderiv j.succ P) * W j)
        = F * Q := by sorry
