-- Prove2me | Theorems.hex_19.hex_e2.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isStandardSmooth_one_chart
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_isStandardSmooth_one_chart
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:31.783776+00:00
-- url     : https://prove2.me/theorems/19e2b106-2a70-5690-bd6f-3d97b4a89b20
-- title:
--   Standard smooth charts at generic points
-- statement:
--   Let $R'$ be a domain with fraction field $K'$, $T$ an $R'[X]$-algebra, $g\in R'[X]$ nonzero in $T$ with $T$ integral over $R'[X]$ after powers of $g$, the integral closure of $R'[X]$ in $T$ finitely presented over $R'$, and its generic fibre smooth over $K'$. For every prime $y$ of the integral closure lying over $0$, there is $r\notin y$ with the localization at $r$ standard smooth of relative dimension 1 over $R'$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Polynomial.algebra
variable {R' K' T : Type} [CommRing R'] [IsDomain R'] [Field K'] [Algebra R' K']
  [IsFractionRing R' K'] [CommRing T] [IsDomain T] [Algebra R'[X] T] [Algebra R' T]
  [IsScalarTower R' R'[X] T] [Algebra.Etale R'[X] T]

theorem WeilConjectures.TraceFormula.Finiteness.exists_isStandardSmooth_one_chart (g : R'[X])
    (hgi : ∀ t : T, ∃ k : ℕ, IsIntegral R'[X] (algebraMap R'[X] T g ^ k * t))
    (hg0 : algebraMap R'[X] T g ≠ 0)
    [Algebra.FinitePresentation R' (integralClosure R'[X] T)]
    (hsm : Algebra.Smooth K' (K'[X] ⊗[R'[X]] integralClosure R'[X] T))
    (y : Ideal (integralClosure R'[X] T)) [y.IsPrime]
    (hy : y.comap (algebraMap R' (integralClosure R'[X] T)) = ⊥) :
    ∃ r ∉ y, Algebra.IsStandardSmoothOfRelativeDimension 1 R' (Localization.Away r) := by sorry
