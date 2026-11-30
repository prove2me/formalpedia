-- Prove2me | Theorems.hex_14.hex_a3.Thm_HodgeComputer_PolarizedK3Remainder_gysin_exterior_square_support
-- name    : HodgeComputer.PolarizedK3Remainder.gysin_exterior_square_support
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T08:44:01.794488+00:00
-- url     : https://prove2.me/theorems/14a30d23-ea13-4da0-ac64-527737e5a3f6
-- title:
--   Nonzero Gysin image on $\Lambda^2 V_2$ implies certificate support
-- statement:
--   For the polarized-k3-remainder instance, prove that a nonzero Gysin image of the projected source in the exterior square $\Lambda^2 V_2$ of the weight-two primitive cohomology produces a NormalChart residue solution: there exist a legal denominator $S$ and homogeneous numerators $W_j$ of degree $\deg S+1$ with
--   $$\operatorname{residue}_{F,A}(S,W)=F\cdot Q.$$
--   This is the geometric Ch.~3A.6 / End$_{\mathrm{Hdg}}(T)=\mathbb Q$ support route, parallel to the computational degree-ten cut.
-- source:
--   hodge.computer docs Ch. 3A.6 Gysin/support; End_Hdg(T)=Q obstruction notes; PolarizedK3Remainder residue_solvable geometric alt

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
set_option autoImplicit false
open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

theorem HodgeComputer.PolarizedK3Remainder.gysin_exterior_square_support :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 1)) ∧
      NormalChart.residue F A S W = F * Q := by sorry
