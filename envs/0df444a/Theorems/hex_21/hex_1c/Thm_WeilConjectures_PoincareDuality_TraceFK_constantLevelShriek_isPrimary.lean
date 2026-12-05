-- Prove2me | Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
-- name    : WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isPrimary
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:05:47.742578+00:00
-- url     : https://prove2.me/theorems/211c1c0e-42ab-573f-8770-3656b308d2dc
-- title:
--   Compactly supported pushforward of constants is ℓ-primary
-- statement:
--   Here `lerayShriekAb j p` $=Rp_*\circ j_!$ is compactly supported pushforward along an open $j:X\to P$ followed by $p:P\to S$, and `constantLevelComplex ℓ X` the system of constant sheaves $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ in degree 0. Each cohomology sheaf of $Rp_*j_!\Lambda_\nu$ is killed by a power of $\ell$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isPrimary (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) (ν : ℕ) (a : ℤ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
      ((constantLevelComplex ℓ X ⋙ lerayShriekAb j p).obj ν)) = 0 := by sorry
