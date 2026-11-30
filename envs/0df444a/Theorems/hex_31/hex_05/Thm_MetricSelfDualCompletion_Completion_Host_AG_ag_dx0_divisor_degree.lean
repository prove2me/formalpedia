-- Prove2me | Theorems.hex_31.hex_05.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_dx0_divisor_degree
-- name    : MetricSelfDualCompletion.Completion.Host.AG.ag_dx0_divisor_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:41:51.411647+00:00
-- url     : https://prove2.me/theorems/3105024d-9f47-533c-937b-8b14d1837a5c
-- title:
--   $\deg(dx_0) = 2g-2$ on the Garcia–Stichtenoth level $E_h$
-- statement:
--   Let $E_h$ be level $h$ of the second Garcia–Stichtenoth tower over $\mathbb F_{256}$ ($q=16$), with bottom coordinate $x_0$, and assume $\mathbb F_{256}$ is the full constant field of $E_h$. Let $g$ be the genus of $E_h$, and let $\operatorname{div}(dx_0)$ be the divisor of the differential $dx_0$, the canonical generator of the differential module of $E_h/\mathbb F_{256}(x_0)$. Then
--
--   $$\deg \operatorname{div}(dx_0) = 2g-2.$$
--
--   This is the Riemann–Roch degree of a canonical divisor, specialized to the differential $dx_0$. It is the global input to the genus bound $g(E_h)\le 16\cdot 16^h$.
-- source:
--   Stichtenoth, Algebraic Function Fields and Codes (2nd ed.), Corollary 1.5.16; applied to the GS96 tower (Garcia–Stichtenoth 1996, J. Number Theory 61, Section 2)

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Definitions.hex_1b.hex_95.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Genus
import Definitions.hex_9e.hex_db.Def_QEC_Coding_AlgebraicGeometry_Differentials_CanonicalDifferential
import Theorems.hex_c0.hex_3c.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_functionFieldDifferentialGenerator_ne_zero

namespace MetricSelfDualCompletion.Completion.Host.AG

open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential

theorem ag_dx0_divisor_degree (h : ℕ)
    [@IsFullConstantField F256 (SourceField h) _ _
      (@AffinePlace.constantAlgebra F256 (SourceField h) _ _ (agPolyAlgebra h))] :
    Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h))
        (differentialDivisor (k := F256) (F := SourceField h)
          (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
          functionFieldDifferentialGenerator_ne_zero) =
      2 * (GlobalPlace.functionFieldGenus F256 (SourceField h) : ℤ) - 2 := by sorry

end MetricSelfDualCompletion.Completion.Host.AG
