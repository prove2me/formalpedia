-- Prove2me | Theorems.hex_41.hex_05.Thm_WeilConjectures_Etale_TraceFlat_supportCounitTransport
-- name    : WeilConjectures.Etale.TraceFlat.supportCounitTransport
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:33:57.693492+00:00
-- url     : https://prove2.me/theorems/41056e85-bc7a-52a9-9445-a9f029a4970c
-- title:
--   Transport of the forget-support counit along cartesian squares
-- statement:
--   For cartesian squares $U'=U\times_PP'$ (open immersions $j$, $j'$) and $P'=P\times_YY'$ (maps $p$, $p'$, $i$, $v$) (universe $0$) and $F$ on $Y_{ét}$, $i^{*}$ of the forget-support map $j_!(p\circ j)^{*}F\to p^{*}F$ agrees, after the canonical isomorphisms, with the forget-support map for $(j',p')$ applied to $v^{*}F$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_da.Def_WeilConjectures_Etale_TraceFlatSupportCounitMate
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
local notation "PB" => smallEtalePullback
local notation "C" => smallEtalePullbackComp
variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  (F : SmallEtaleAbelianSheaf Y)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.supportCounitTransport :
    (PB i).map ((shriek j).map ((C j p).hom.app F ≫
        (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
        (shriekAdj j).counit.app ((PB p).obj F)) ≫
      (sqPullIso p v p' i hP.w.symm).hom.app F =
    (shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F) ≫
      (shriek j').map (
        (PB u).map ((C j p).hom.app F ≫ (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
        (restrCartesianMate j i u j' hJ).app ((PB p).obj F) ≫
        (restr j').map ((sqPullIso p v p' i hP.w.symm).hom.app F)) ≫
      (shriekAdj j').counit.app ((PB p').obj ((PB v).obj F)) := by sorry
