-- Prove2me | Theorems.hex_39.hex_9f.Thm_WeilConjectures_CurveTrace_Nonreduced_compactTransfer_eq_mul_reduced
-- name    : WeilConjectures.CurveTrace.Nonreduced.compactTransfer_eq_mul_reduced
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:20.214457+00:00
-- url     : https://prove2.me/theorems/399ff573-2d62-572f-88da-3c3b9ad6e227
-- title:
--   The transfer of a non-reduced curve is its generic multiplicity times the transfer of its reduction
-- statement:
--   Let $k$ be algebraically closed, $Y$ irreducible and smooth of relative dimension $1$ over $k$ with open immersion $j_Y:Y\to P$, $u:X\to Y$ flat, quasi-finite, of finite presentation with $X$ irreducible of generic multiplicity $d$ and $X_{\mathrm{red}}$ smooth of relative dimension $1$, $(j,p)$ an open-in-finite model of $j_Yu$ ($pj$ flat of finite presentation), and $n$ invertible. For $z\in H^2(Q,j_!(pj)^*j_{Y!}\mu_n)$, the transfer of $z$ equals $d$ times the transfer, on the reduced model $(j',\,Q_{\mathrm{red}}\to Q\to P)$, of the restriction of $z$ to the reduction.
--   `compactTransfer j p F` is the transfer $H^2(Q,j_!(pj)^*F)\to H^2(P,F)$ induced in degree $2$ by the supported trace of the open-in-finite model $(j,p)$ (SGA 4, Exp. XVII, 6.2.3).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.5 and its proof, pp. 307–308; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

theorem WeilConjectures.CurveTrace.Nonreduced.compactTransfer_eq_mul_reduced {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [IrreducibleSpace X] (d : ℕ) (hd : ∀ i, genericMultiplicity X i = d)
    [SmoothOfRelativeDimension 1 (reducedOpenMap j ≫ reductionInclusion Q ≫ p ≫ pY)]
    [Flat (reducedOpenMap j ≫ reductionInclusion Q ≫ p)]
    [LocallyOfFinitePresentation (reducedOpenMap j ≫ reductionInclusion Q ≫ p)]
    (n : ℕ) (hn : (n : k) ≠ 0)
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    compactTransfer j p ((shriek jY).obj (mu Y n)) z =
      d • compactTransfer (reducedOpenMap j) (reductionInclusion Q ≫ p) ((shriek jY).obj (mu Y n))
        ((compactH (reducedOpenMap j) 2).map (reducedModelCoeff j p ((shriek jY).obj (mu Y n)))
          (reductionRestrictionCoeff j _ z)) := by sorry
