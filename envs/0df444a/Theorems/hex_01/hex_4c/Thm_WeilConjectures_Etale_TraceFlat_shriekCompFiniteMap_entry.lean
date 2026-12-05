-- Prove2me | Theorems.hex_01.hex_4c.Thm_WeilConjectures_Etale_TraceFlat_shriekCompFiniteMap_entry
-- name    : WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_entry
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:35:21.473426+00:00
-- url     : https://prove2.me/theorems/014c3858-99da-5066-b5dd-33c3aaf9ac51
-- title:
--   Matrix entries of the comparison $(f\circ a)_!\to f_*a_!$ at a geometric point
-- statement:
--   Let $a:V\to C$ be étale, $f:C\to X$ finite with $a\circ f$ étale (universe $0$); write $P=V\times_XC$ (along $f\circ a$ and $f$) with projections $p:P\to V$, $b:P\to C$, and $d:V\to P$ the graph of $a$ (open and closed). For a geometric point $u$ of $V$, an abelian sheaf $G$ on $V_{ét}$ and a fibre point $t$ of $p$ over $u$: the generator of the stalk of $(f\circ a)_!G$ at $u$, followed by the comparison map to $f_*a_!G$ and the stalk component at the fibre point of $f$ corresponding to $t$, equals the unit of $a_!$ followed by the section-supported unit and the component at $t$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
import Mathlib
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)
local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "s" => u ≫ (a ≫ f)
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_entry (G : SmallEtaleAbelianSheaf V) (t : FibPt p u) :
    let H := (shriek a).obj G
    let ψ := (Scheme.pointSmallEtale u).sheafFiber (A := Ab.{1})
    let y := (shriekAdj a).unit.app G ≫ (restrIsoPullback a).hom.app H
    let x := (sectionSupportedUnit d p b a (finiteShriekGraph_left a f)
      (finiteShriekGraph_right a f)).app H
    (shriekStalkGenerator (a ≫ f) s ⟨u, rfl⟩ G ≫
      (Scheme.pointSmallEtale s).sheafFiber.map ((shriekCompFiniteMap a f).app G) ≫
      stalkMap f s H (fibPtEquiv (finiteShriekSquare a f) u t)) ≫
      (sheafFiberPullbackIso b t.val).hom.app H =
    ψ.map y ≫ (ψ.map x ≫ stalkMap p u ((smallEtalePullback b).obj H) t) := by sorry
