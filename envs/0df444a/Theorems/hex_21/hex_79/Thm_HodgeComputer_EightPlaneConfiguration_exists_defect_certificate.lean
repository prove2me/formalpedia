-- Prove2me | Theorems.hex_21.hex_79.Thm_HodgeComputer_EightPlaneConfiguration_exists_defect_certificate
-- name    : HodgeComputer.EightPlaneConfiguration.exists_defect_certificate
-- status  : Open
-- author  : @karlmpac
-- created : 2026-12-11T13:27:07.920364+00:00
-- url     : https://prove2.me/theorems/21794545-928d-56a4-ac7f-f77a46d05180
-- title:
--   Eight-plane contact arrangement: existence of a cleared defect certificate
-- statement:
--   Fix the eight-plane contact arrangement polynomial $F \in \mathbb{C}[X_0,\dots,X_5]$, the explicit sextic defining the HodgeComputer eight-plane configuration, and the monomial $A = X_0^3 X_3^3$.
--
--   The strict certificate problem for the pair $(F, A)$ asks for a nonzero homogeneous denominator $\Delta$, relatively prime to $F$, and a polynomial vector field $M$ with $M_i$ homogeneous of degree $\deg \Delta + 1$, satisfying the directional equation $\mathrm{dir}_F(M) = A\,\Delta$ and the divergence-free condition $\mathrm{divnum}_\Delta(M) = 0$.
--
--   This problem asks for the intermediate, cleared form: a pair $(S, W)$ carrying exactly the same hygiene --- $S \neq 0$, $S$ homogeneous, $S$ relatively prime to $F$, and each $W_i$ homogeneous of degree $\deg S + 1$ --- that solves the single cleared (defect) equation
--   $$A\,S^2 - S \cdot \mathrm{dir}_F(W) + F \cdot \mathrm{divnum}_S(W) = 0.$$
--
--   By the Euler normalization lemma `HodgeComputer.strict_of_defect_certificate` (which applies since $F$ is homogeneous of degree $6 = n+1$), such a cleared certificate upgrades to a strict certificate for the pair $(F, A)$: conversely a strict certificate is itself a cleared certificate, so the two problems are equivalent. The two $\mathrm{divnum}$-graded obstructions that make the strict problem difficult are decoupled here into one equation; solving it is the open core of the eight-plane certificate search (the denominator degree is known to be at least $7$).
-- source:
--   Prove2Me mission: Eight planes - contact arrangement (hodge.computer); reduction child of HodgeComputer.EightPlaneConfiguration.exists_strict_certificate

import Definitions.hex_68.hex_34.Def_HodgeComputerEightPlaneConfiguration
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.EightPlaneConfiguration

theorem HodgeComputer.EightPlaneConfiguration.exists_defect_certificate :
    ∃ (S : AmbientPoly n) (W : Fin 6 → AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ IsRelPrime F S ∧
      (∀ i, (W i).IsHomogeneous (S.totalDegree + 1)) ∧
      defect F A S 1 W = 0 := by sorry
