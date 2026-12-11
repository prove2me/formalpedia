-- Prove2me | Theorems.hex_13.hex_6c.Thm_HodgeComputer_EightPlaneConfiguration_F_homogeneous
-- name    : HodgeComputer.EightPlaneConfiguration.F_homogeneous
-- status  : Proved
-- author  : @karlmpac
-- created : 2026-12-11T13:27:07.890014+00:00
-- url     : https://prove2.me/theorems/136cb49c-8891-5880-9171-18eb25ed0c5f
-- title:
--   Eight-plane contact arrangement: the contact sextic $F$ is homogeneous of degree $6$
-- statement:
--   The HodgeComputer eight-plane contact arrangement is defined, in the homogeneous coordinate ring $\mathbb{C}[X_0,\dots,X_5]$ of $\mathbb{P}^5$, by an explicit polynomial $F$ given as a sum of $236$ monomial terms with rational coefficients. The theorem asserts that $F$ is homogeneous of degree $6$: every monomial occurring in $F$ has total degree exactly $6$, so $F$ defines a sextic hypersurface in $\mathbb{P}^5$.
--
--   This is a basic structural fact about the arrangement polynomial, extracted as a standalone lemma: it is one of the hygiene hypotheses under which the certificate theory for the eight-plane instance is developed (the strict-certificate existence problem for the pair $(F, A)$ with $A = X_0^3 X_3^3$ assumes the Euler relation $\sum_i X_i \partial_i F = 6 F$, whose normalization requires $F$ to be homogeneous of degree $6 = n+1$). The verification is a mechanical computation over the literal $236$-term expansion, here supplied as a fully elaborated proof term combining homogeneity of each monomial and closure of homogeneity under addition.
-- source:
--   Prove2Me mission: Eight planes - contact arrangement (hodge.computer); companion lemma to theorem HodgeComputer.EightPlaneConfiguration.exists_strict_certificate

import Definitions.hex_68.hex_34.Def_HodgeComputerEightPlaneConfiguration

set_option autoImplicit false
open HodgeComputer HodgeComputer.EightPlaneConfiguration

theorem HodgeComputer.EightPlaneConfiguration.F_homogeneous : F.IsHomogeneous 6 := by sorry
