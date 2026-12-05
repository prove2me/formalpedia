-- Prove2me | Theorems.hex_15.hex_f1.Thm_WeilConjectures_PoincareDuality_TraceFK_relativeCurveTransferClass_degree
-- name    : WeilConjectures.PoincareDuality.TraceFK.relativeCurveTransferClass_degree
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:20.367728+00:00
-- url     : https://prove2.me/theorems/15f15e7e-e0ab-5430-b42b-43173182a560
-- title:
--   The degree of the transferred class is the value of the curve trace
-- statement:
--   Let $\rho:A\to\Omega$, $v:\mathbb P^1_\Omega\to\mathbb P^1_A$, $m$ and $\zeta$ as above, and $(j,p)$ a finite model over $\mathbb P^1_\Omega$. For $z\in H^2(P,j_!\mathbb Z/m)$, the fibre degree of the relative curve transfer class of $z$ is the value at $z$ of the curve trace.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_4b.hex_78.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
import Definitions.hex_43.hex_47.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineFibreClassTraceHeavy
import Definitions.hex_67.hex_7b.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClassHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve
variable {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (ρ : A →+* Ω) (v : P1 Ω ⟶ P1 A) (m : ℕ) [NeZero m]
  {ζ : A} (hζ : ζ ^ m = 1)
  (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
  (hmΩ : (m : Ω) ≠ 0)
variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ (P1 Ω)) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.relativeCurveTransferClass_degree
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (z : ((shriek j).obj (constZN U m)).H 2) :
    projectiveLineFibreDegree ρ v m hζ hu hmΩ
        (relativeCurveTransferClass v m j p z) =
      chartCurveTraceValue j p (P1.π Ω) m hmΩ (isPrimitiveRoot_map m hζ hu ρ) z := by sorry
