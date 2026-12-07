-- Prove2me | Theorems.hex_35.hex_51.Thm_WeilConjectures_CurveTrace_FrameShriek_exists_perfect_descended_regular
-- name    : WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:22.51019+00:00
-- url     : https://prove2.me/theorems/355157fc-b74d-5d8e-bed0-2f0d0f3c90f6
-- title:
--   The descended regular complex is perfect over the group ring
-- statement:
--   Let $k$ be a finite field, $X$ proper, smooth, geometrically integral of relative dimension $1$ over $k$ (universe $0$), $U\subseteq X$ open, $R$ a finite frame cover over $U$ with finite coefficients $M$ and $n\ne0$ invertible in $k$. The descended regular complex is homotopy equivalent to a complex of finite projective $\mathbb Z/n[\operatorname{Aut}M]$-modules, zero outside degrees $0,1,2$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.FrameShriek
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
include hn

theorem WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular :
    ∃ (P : CochainComplex (ModuleCat.{1} (FrameFibreModule.algebra R n)) ℤ),
      Nonempty (HomotopyEquiv P (descendedRegularComplex c U R n)) ∧
        (∀ i, Finite (P.X i)) ∧
          (∀ i, Module.Projective (FrameFibreModule.algebra R n) (P.X i)) ∧
            (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by sorry
