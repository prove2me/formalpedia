-- Prove2me | Theorems.hex_1c.hex_dd.Thm_WeilConjectures_TraceFormula_Lam_GL_powExact
-- name    : WeilConjectures.TraceFormula.Lam.GL_powExact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T18:04:15.291989+00:00
-- url     : https://prove2.me/theorems/1cdd045f-5e95-5f66-98e2-68984401b9aa
-- title:
--   The Godement terms of the constant sheaf Z/l^(n+1) satisfy ker(l^j) = image(l^(n+1-j))
-- statement:
--   Let $X$ be a scheme, $\ell$ a prime and $\nu\ge0$. In every degree $q$, the term of the Godement complex of global sections of the constant sheaf $\mathbb Z/\ell^{\nu+1}$ on the small étale site of $X$, as a $\mathbb Z/\ell^{\nu+1}$-module, satisfies: for $0\le j\le\nu+1$, an element killed by $\ell^j$ is a multiple of $\ell^{\nu+1-j}$. In particular these terms are flat.
-- source:
--   P. Deligne, SGA 4 1/2, Rapport sur la formule des traces, 4.12 (b) and (c): the cohomology complexes are replaced by complexes with flat components, compatible with extension of scalars, by means of the Godement resolution, pp. 97-98 (PDF pp. 102-103); SGA 4, tome 3 (reedition), Exposé XVII, 4.2.10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_80.hex_57.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientColimits
import Definitions.hex_69.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientExact
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_8d.hex_ce.Def_WeilConjectures_CurveTrace_PerfectSectionsEvaluation
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_5d.hex_a0.Def_WeilConjectures_TraceFormula_CorollaryLamAlg
import Definitions.hex_b1.hex_7e.Def_WeilConjectures_TraceFormula_CorollaryLamExact
import Definitions.hex_6b.hex_fd.Def_WeilConjectures_TraceFormula_CorollaryLamGodement
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

set_option autoImplicit false
open WeilConjectures.TraceFormula.Lam
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.TraceFormula.Model

theorem WeilConjectures.TraceFormula.Lam.GL_powExact (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (ν q : ℕ) : PowExact ℓ (ν + 1) ((GLz ℓ X ν).X q) := by sorry
