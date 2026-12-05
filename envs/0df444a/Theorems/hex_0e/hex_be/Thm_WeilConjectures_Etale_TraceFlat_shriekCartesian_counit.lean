-- Prove2me | Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit
-- name    : WeilConjectures.Etale.TraceFlat.shriekCartesian_counit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:40.426142+00:00
-- url     : https://prove2.me/theorems/0ebe6dec-2a11-5802-a9a9-3c567f3fc7e2
-- title:
--   Counits of extension by zero along a cartesian square
-- statement:
--   For a cartesian square $U'=U\times_PP'$ with $j$, $j'$ étale and $i:P'\to P$ (universe $0$), and $G$ on $P_{ét}$: the base change isomorphism $i^{*}j_!\cong j'_!u^{*}$, followed by $j'_!$ of the mate and the counit of $j'_!\dashv j'^{*}$, equals $i^{*}$ of the counit of $j_!\dashv j^{*}$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_da.Def_WeilConjectures_Etale_TraceFlatSupportCounitMate

open WeilConjectures WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.CurveTrace.ParallelComponents
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
local notation "PB" => smallEtalePullback
variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.shriekCartesian_counit (G : SmallEtaleAbelianSheaf P) :
    (shriekCartesianIso j i u j' h).hom.app ((restr j).obj G) ≫
      (shriek j').map ((restrCartesianMate j i u j' h).app G) ≫
      (shriekAdj j').counit.app ((PB i).obj G) =
    (PB i).map ((shriekAdj j).counit.app G) := by sorry
