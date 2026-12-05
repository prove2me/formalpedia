-- Prove2me | Theorems.hex_32.hex_8d.Thm_WeilConjectures_CurveTrace_Nonreduced_curveTrace_transfer
-- name    : WeilConjectures.CurveTrace.Nonreduced.curveTrace_transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:19.023183+00:00
-- url     : https://prove2.me/theorems/328d577a-b235-595e-8bb7-634a830deca7
-- title:
--   Lemma 1.1.5 for a smooth irreducible target: $\mathrm{Tr}_Y\circ\mathrm{Tr}_u=\mathrm{Tr}_X$
-- statement:
--   Let $k$ be algebraically closed, $Y$ a smooth irreducible curve with a dense open immersion $j_Y$ into a proper smooth $P$ of relative dimension $1$, $u:X\to Y$ flat, quasi-finite, of finite presentation with $X$ a curve, $(j,p)$ an open-in-finite model of $j_Yu$ with $j$ dense, $n\ge1$ invertible, and $D_X$, $D_Y$ trace constructions. For $z\in H^2(Q,j_!(pj)^*j_{Y!}\mu_n)$, $\operatorname{Tr}_{D_Y}(\operatorname{Tr}_u z)=\operatorname{Tr}_{D_X}(\kappa z)$, where $\operatorname{Tr}_u$ is the transfer and $\kappa$ the transfer coefficients.
--   `compactTransfer j p F` is the transfer $H^2(Q,j_!(pj)^*F)\to H^2(P,F)$ induced in degree $2$ by the supported trace of the open-in-finite model $(j,p)$ (SGA 4, Exp. XVII, 6.2.3).
--   `transferCoeff u jY j p h n` is the coefficient map $(pj)^*j_{Y!}\mu_{Y,n}\to\mu_{X,n}$ of the transfer, for $pj=j_Yu$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.5 and its proof, pp. 307–309. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

theorem WeilConjectures.CurveTrace.Nonreduced.curveTrace_transfer {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY)
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p] (hXdense : DenseRange j)
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j ≫ p ≫ pY)] [LocallyOfFinitePresentation (j ≫ p ≫ pY)] [QuasiCompact (j ≫ p ≫ pY)]
    [IsSeparated (j ≫ p ≫ pY)] (hCurve : (j ≫ p ≫ pY).HasRelativeDimension 1)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (DX : Construction j (p ≫ pY) n hn) (DY : Construction jY pY n hn)
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    trace DY (compactTransfer j p ((shriek jY).obj (mu Y n)) z) =
      trace DX ((compactH j 2).map (transferCoeff u jY j p h n) z) := by sorry
