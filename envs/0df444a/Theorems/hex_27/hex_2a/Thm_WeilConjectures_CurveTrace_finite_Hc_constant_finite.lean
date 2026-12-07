-- Prove2me | Theorems.hex_27.hex_2a.Thm_WeilConjectures_CurveTrace_finite_Hc_constant_finite
-- name    : WeilConjectures.CurveTrace.finite_Hc_constant_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:17.23655+00:00
-- url     : https://prove2.me/theorems/272a49ad-7bbc-5e4e-8aad-df5cffdf536d
-- title:
--   Compactly supported cohomology of an open curve with finite coefficients is finite
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed, $i:Z\to X$ closed with $Z$ finite over $k$, $n$ invertible in $k$ and $M$ a finite group killed by $n$. Then $H^q(X,j_!j^{*}\underline M)$ is finite for every $q$, $j$ the complement of $Z$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.6 (tag 0GJA): the statements of Situation 83.1 hold for $F$ iff they hold for $j_!j^{-1}F$, $j$ a dense open immersion, p. 154. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X Z : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.CurveTrace.finite_Hc_constant_finite (n : ℕ) (hn : (n : k) ≠ 0)
    (M : Ab.{1}) [Finite (ToType M)] (hM : ∀ m : ToType M, n • m = 0) (q : ℕ) :
    Finite (Hc i (const X M) q) := by sorry
