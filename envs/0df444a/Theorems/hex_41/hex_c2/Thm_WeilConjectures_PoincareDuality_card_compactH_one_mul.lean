-- Prove2me | Theorems.hex_41.hex_c2.Thm_WeilConjectures_PoincareDuality_card_compactH_one_mul
-- name    : WeilConjectures.PoincareDuality.card_compactH_one_mul
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T17:54:33.986237+00:00
-- url     : https://prove2.me/theorems/41c22bd2-25c8-5e8a-b2ad-e00ca6bba140
-- title:
--   Order of the first compactly supported cohomology group
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. $|H^1(X,j_!\Lambda_\nu)|\cdot\ell^{\nu+1}=|H^1(X,\Lambda_\nu)|\cdot(\ell^{\nu+1})^{|Z(K)|}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5b.hex_91.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryCard

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)] [Nonempty Z]
include c

theorem WeilConjectures.PoincareDuality.card_compactH_one_mul (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) :
    Nat.card (SmallEtaleCohomology X
      ((shriek (jCompl i)).obj (const (openCompl i).toScheme (Lam.{0} ℓ ν))) 1) *
        (ℓ ^ (ν + 1)) =
      Nat.card (Hfin ℓ X ν 1) * (ℓ ^ (ν + 1)) ^ Nat.card (BoundaryPoints (i ≫ c)) := by sorry
