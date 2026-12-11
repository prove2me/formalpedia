-- Prove2me | Theorems.hex_2e.hex_4b.Thm_HodgeComputer_EightPlaneConfiguration_certificate_defect
-- name    : HodgeComputer.EightPlaneConfiguration.certificate_defect
-- status  : Open
-- author  : @karlmpac
-- created : 2026-12-11T11:37:13.644273+00:00
-- url     : https://prove2.me/theorems/2e4bc1ba-4e16-58c0-8dc5-438b5c7171c8
-- title:
--   Defect-form certificate for the EightPlaneConfiguration normal chart
-- statement:
--   There exist a nonzero homogeneous polynomial $S$, relatively prime to the “Eight planes · contact arrangement” sextic $F$, five polynomials $W_j$ homogeneous of degree $\deg S + 1$, and a polynomial $Q$ such that the cleared defect of the normal-chart vector field equals $F^2 Q$: $$\operatorname{defect}\bigl(F, A, D, 1, N\bigr) = F^2 Q, \qquad D = (\partial_0 F)\, S,$$ where $N$ is the normal-chart numerator built from $S$ and $W$ (its first component is $A S - \sum_{j} (\partial_{j+1} F) W_j$ and its remaining components are $(\partial_0 F) W_j$), $A = X_0^3 Y_0^3$ with $Y_0$ the fourth ambient coordinate, and the pole parameter is $q = 1$. By the proved identities `HodgeComputer.NormalChart.residue_eq_divergenceNumerator` and `HodgeComputer.NormalChart.directional_eq_source` (together with $F \neq 0$), this defect form is equivalent to the residue equation of `normalChart_residue_solvable`: the first normalized equation $\operatorname{directional}(F, N) = A D$ holds identically in the chart, so the defect collapses to $F$ times the cleared divergence defect, which is the residue. Context for solvers: this instance is the open “eight-plane-configuration” case of the hodge.computer sextics project. No certificate is currently known; kejace (https://github.com/hodge-computer/sextics/discussions/176) proved that any certificate for this instance requires a denominator of degree $\ge 7$, i.e. $\deg S \ge 2$ in normal-chart coordinates.
-- source:
--   Child node of the reduction of HodgeComputer.EightPlaneConfiguration.normalChart_residue_solvable (Prove2Me mission: Eight planes · contact arrangement); defect-form restatement via HodgeComputer.NormalChart.residue_eq_divergenceNumerator and HodgeComputer.NormalChart.directional_eq_source; template: HodgeComputer.DiagonalPermutation.certificate_defect. Instance data: https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/data/eight-plane-configuration/instance.rec; normalized equations: https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/docs/01-certificates.md, “One denominator and the normalized equations”, E1 and E2.

import Definitions.hex_68.hex_34.Def_HodgeComputerEightPlaneConfiguration
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.EightPlaneConfiguration

theorem HodgeComputer.EightPlaneConfiguration.certificate_defect :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 1)) ∧
      defect F A (NormalChart.denominator F S) 1 (NormalChart.numerator F A S W) = F ^ 2 * Q := by sorry
