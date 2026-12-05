-- Prove2me | Theorems.hex_34.hex_6d.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_bijective_of_isIntegral
-- name    : WeilConjectures.CurveTrace.Nonreduced.trace_bijective_of_isIntegral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:31:04.093733+00:00
-- url     : https://prove2.me/theorems/346d538b-fe72-5f8f-8bf9-f7d40ec3eace
-- title:
--   For an integral curve the trace $H^2_c(X,\mu_n)\to\mathbb Z/n$ is bijective
-- statement:
--   Let $k$ be algebraically closed, $X$ an integral curve compactified by an open immersion $j:X\to P$ and $p:P\to\operatorname{Spec}k$, $n\ge1$ invertible in $k$, and $D$ a trace construction. Then the trace $\operatorname{Tr}_D:H^2_c(X,\mu_n)\to\mathbb Z/n$ (`trace D`) is bijective (one component, of multiplicity $1$).
--   A `Construction j p n hn` packages the data defining the trace $\operatorname{Tr}_X:H^2_c(X,\mu_n)\to\mathbb Z/n$ of a curve $X$ over an algebraically closed field $k$ (compactified by $(j,p)$): the identification of $H^2_c$ with $(\mathbb Z/n)^{c}$ over the irreducible components, and the multiplicities.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.3, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.CurveTrace.Nonreduced.trace_bijective_of_isIntegral {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    [IsOpenImmersion j] {p : P ⟶ Spec (.of k)} {n : ℕ} [NeZero n] {hn : (n : k) ≠ 0}
    (D : Construction j p n hn) [IsIntegral X] : Function.Bijective (trace D) := by sorry
