-- Prove2me | Theorems.hex_26.hex_69.Thm_WeilConjectures_CurveTrace_Nonreduced_compactH_two_preserves_torsion_cokernel
-- name    : WeilConjectures.CurveTrace.Nonreduced.compactH_two_preserves_torsion_cokernel
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:50:52.551156+00:00
-- url     : https://prove2.me/theorems/2669b4b5-35c2-5b36-a665-fb996c5a7a84
-- title:
--   $H^2_c$ preserves cokernels of maps between $n$-torsion sheaves on a curve
-- statement:
--   In the setting of the section (an open immersion $j:U\to P$ into a proper curve over an algebraically closed field, $n$ invertible), for a map $u:F\to G$ of sheaves killed by $n$, the functor $H^2(P,j_!-)$ (`compactH j 2`) preserves the cokernel of $u$.
--   For an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.8.1, pp. 224–225; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.4, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.CurveTrace
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)
variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hDim : topologicalKrullDim U ≤ 1) (n : ℕ) (hn : (n : K) ≠ 0)
include p hDim hn

theorem WeilConjectures.CurveTrace.Nonreduced.compactH_two_preserves_torsion_cokernel
    {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G)
    (hNF : n • 𝟙 F = 0) (hNG : n • 𝟙 G = 0) :
    PreservesColimit (parallelPair u 0) (compactH j 2) := by sorry
