-- Prove2me | Theorems.hex_05.hex_4d.Thm_WeilConjectures_TraceFormula_Proj_PhiGood_of_isGE
-- name    : WeilConjectures.TraceFormula.Proj.PhiGood.of_isGE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:05.013777+00:00
-- url     : https://prove2.me/theorems/054dcf9d-5ee9-5a2d-b229-714fc3860ab1
-- title:
--   A good property on bounded-below complexes
-- statement:
--   Assume $\Phi$ preserves lower bounds, $V\le0$ and $\Phi(V)\le0$, and that $A[n]$ is $\Phi$-good whenever $P(A)$. Then every bounded-below complex whose cohomology objects satisfy $P$ is $\Phi$-good.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory
variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (Φ : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ) [Φ.CommShift ℤ]
  [Φ.IsTriangulated] (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

theorem WeilConjectures.TraceFormula.Proj.PhiGood.of_isGE (hPi : ∀ {A B : 𝒜}, (A ≅ B) → P A → P B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P A → ΦGood Φ V ((singleFunctor 𝒜 n).obj A))
    (hΦ : ∀ (X : DerivedCategory 𝒜) (b : ℤ), X.IsGE b → (Φ.obj X).IsGE b)
    [V.IsLE 0] (hV : (Φ.obj V).IsLE 0) (X : DerivedCategory 𝒜) (a : ℤ) [X.IsGE a]
    (hX : ∀ i, P ((homologyFunctor 𝒜 i).obj X)) : ΦGood Φ V X := by sorry
