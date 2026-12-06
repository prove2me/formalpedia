-- Prove2me | Theorems.hex_2b.hex_99.Thm_WeilConjectures_TraceFormula_Univ_perfectModelHyp
-- name    : WeilConjectures.TraceFormula.Univ.perfectModelHyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T18:19:02.325675+00:00
-- url     : https://prove2.me/theorems/2b99cc5e-a7a9-53e1-a176-4c8d28d8644e
-- title:
--   Smooth projective varieties over finite fields admit perfect models of their l-adic cohomology
-- statement:
--   Let $p$ and $\ell$ be primes. For every finite field $k$ of characteristic $p$ and every smooth, geometrically irreducible, projective $k$-scheme $X$ of relative dimension $n$, if $\ell\ne p$ there is a perfect model of the $\ell$-adic cohomology of $X_{\bar k}$ with the geometric Frobenius: compatible bounded complexes of finite free $\mathbb Z/\ell^{\nu+1}$-modules, given by matrices and concentrated in degrees $0$ to $2n$, with Frobenius endomorphisms, computing $H^\bullet(X_{\bar k},\mathbb Z/\ell^{\nu+1})$ with its Frobenius for every $\nu$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.9-4.12: the complexes $K_n=R\Gamma_c(X,\mathbb Z/\ell^{n+1})$ are perfect, compatible from one level to the next, and realized by bounded complexes of finite free modules, pp. 95-98 (PDF pp. 100-103); SGA 4, tome 3 (reedition), Exposé XIV, 1.2: finiteness of the cohomology of constructible torsion sheaves. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_ba.hex_44.Def_WeilConjectures_TraceFormula_CorollaryLamMain
import Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
import Definitions.hex_68.hex_dd.Def_WeilConjectures_TraceFormula_CorollaryMinimalExistHeavy1
import Definitions.hex_57.hex_46.Def_WeilConjectures_TraceFormula_CorollaryModEllMain
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain
import Definitions.hex_1b.hex_73.Def_WeilConjectures_TraceFormula_CorollaryPNCdMain
import Definitions.hex_ee.hex_48.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy4
import Definitions.hex_6a.hex_00.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy3
import Definitions.hex_58.hex_9f.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy1
import Definitions.hex_5e.hex_ac.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy2
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
import Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Matrix
open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly WeilConjectures.TraceFormula.Lam
universe u w

theorem WeilConjectures.TraceFormula.Univ.perfectModelHyp (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] : PerfectModelHyp p ℓ := by sorry
