-- Prove2me | Theorems.hex_1a.hex_f4.Thm_WeilConjectures_Etale_chartCurveTrace_etaleAug_surjective
-- name    : WeilConjectures.Etale.chartCurveTrace_etaleAug_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:23.163336+00:00
-- url     : https://prove2.me/theorems/1af446f6-d4ea-5d83-9c03-bdc5bc62af9e
-- title:
--   The curve trace is surjective on an étale refinement
-- statement:
--   For an algebraically closed field $\Omega$, an open immersion $j:U\to Q$ and a finite $p:Q\to\mathbb P^1_\Omega$ with $p\circ j$ flat and locally of finite presentation, $n$ invertible in $\Omega$ and $\zeta$ a primitive $n$-th root of unity, the curve trace value of $z\in H^2(Q,j_!\mathbb Z/n)$ (Lean `chartCurveTraceValue`) is the image of $z$ under the trace of the finite model $H^2(Q,j_!\mathbb Z/n)\to H^2(\mathbb P^1_\Omega,\mathbb Z/n)$ followed by $H^2(\mathbb P^1_\Omega,\mathbb Z/n)\cong H^2(\mathbb P^1_\Omega,\mu_n)\cong\mathbb Z/n$ (through $\zeta$ and the degree). Let $j':W'\to P'$ be an open immersion, $p':P'\to\mathbb P^1_\Omega$ finite with $p'\circ j'$ étale, flat and locally of finite presentation, and $g:U'\to W'$ étale with $U'$ nonempty. Then $z\mapsto$ (curve trace value of $j'_!(\mathrm{aug}_g)(z)$) is a surjection $H^2(P',j'_!g_!\mathbb Z/n)\to\mathbb Z/n$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Theorem 2.9 (trace and duality for curves), PDF p. 364. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_4b.hex_78.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

set_option autoImplicit false
open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.chartCurveTrace_etaleAug_surjective {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {U' W' P' : Scheme.{0}} (j' : W' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ P1 Ω) [IsFinite p']
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')] [AlgebraicGeometry.Etale (j' ≫ p')]
    (g : U' ⟶ W') [AlgebraicGeometry.Etale g] [Nonempty U']
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (n : ℕ) [NeZero n] (hn : (n : Ω) ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) :
    Function.Surjective (fun z : ((shriek j').obj ((shriek g).obj (const U' (ZN n)))).H 2 =>
      chartCurveTraceValue j' p' (P1.π Ω) n hn hζ
        (Sheaf.H.map ((shriek j').map (etaleAug g (ZN n))) 2 z)) := by sorry
