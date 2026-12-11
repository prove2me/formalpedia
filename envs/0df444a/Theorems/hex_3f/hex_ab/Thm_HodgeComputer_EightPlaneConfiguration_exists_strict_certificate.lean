-- Prove2me | Theorems.hex_3f.hex_ab.Thm_HodgeComputer_EightPlaneConfiguration_exists_strict_certificate
-- name    : HodgeComputer.EightPlaneConfiguration.exists_strict_certificate
-- status  : Open
-- author  : @karlmpac
-- created : 2026-12-11T12:09:11.550568+00:00
-- url     : https://prove2.me/theorems/3fabcd94-7ccd-503a-b27b-506baf27bd3e
-- title:
--   Strict certificate for the EightPlaneConfiguration instance
-- statement:
--   There exists a strict certificate for the “Eight planes · contact arrangement” sextic $F$ (the $236$-term hypersurface of https://hodge.computer/#case/eight-plane-configuration with source $A = X_0^3 Y_0^3$, $Y_0$ the fourth ambient coordinate, and pole parameter $q = 1$): a nonzero polynomial $\Delta$, homogeneous of its own degree and relatively prime to $F$, together with six polynomials $M_0, \ldots, M_5$, each homogeneous of degree $\deg \Delta + 1$, satisfying the two strict normalized equations
--   $$\sum_{i=0}^{5} (\partial_i F)\, M_i = A\, \Delta, \qquad \sum_{i=0}^{5} \bigl((\partial_i M_i)\, \Delta - M_i\, \partial_i \Delta\bigr) = 0.$$
--   In the platform's terms these are $\operatorname{directional}(F, M) = A \Delta$ and $\operatorname{divergenceNumerator}(\Delta, M) = 0$: the rational vector field $v = M / \Delta$ has homogeneous components of degree $1 = 6q - 5$, its pairing with the gradient of $F$ reproduces the source $A \Delta$, and its divergence vanishes.
--
--   This is the canonical search form of the certificate problem for this instance: for a fixed $\Delta$, both normalized equations are linear in $M$. No certificate is known; kejace (hodge-computer/sextics discussion #176) proved that any certificate for this instance requires $\deg \Delta \ge 7$. In the source project, the strict form is equivalent to the ordinary certificate form by the homogeneous strictification theorem (docs/01-certificates.md, docs/05-computation.md §5.2); the strict-form bridge `HodgeComputer.FourPlusTwoResidual.coprime_coreCertificate_iff_strict` is the proved analogue for the four-plus-two residual instance.
-- source:
--   Child node of the reduction of HodgeComputer.EightPlaneConfiguration.certificate_defect (Prove2Me mission: Eight planes · contact arrangement); strict normalized form per https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/docs/01-certificates.md (“One denominator and the normalized equations”, E1 and E2). Instance data: https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/data/eight-plane-configuration/instance.rec.

import Definitions.hex_68.hex_34.Def_HodgeComputerEightPlaneConfiguration
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.EightPlaneConfiguration

theorem HodgeComputer.EightPlaneConfiguration.exists_strict_certificate :
    ∃ (Δ : AmbientPoly n) (M : Fin 6 → AmbientPoly n),
      Δ ≠ 0 ∧ Δ.IsHomogeneous Δ.totalDegree ∧ IsRelPrime F Δ ∧
      (∀ i, (M i).IsHomogeneous (Δ.totalDegree + 1)) ∧
      directional F M = A * Δ ∧
      divergenceNumerator Δ M = 0 := by sorry
